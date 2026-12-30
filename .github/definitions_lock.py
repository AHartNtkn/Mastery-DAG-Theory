"""Decides whether a pull request changes anything that .github/locked.txt lists.

It runs from main, and reads the pull request only as data. If nothing locked changes, the pull request can be merged. If something does,
the run waits for Anthony, and its summary shows the argument for the change and the change itself.
"""
import hashlib
import json
import os
import re
import subprocess
import sys

LIST = ".github/locked.txt"
HEADINGS = ["What would change", "Why it is better than the present version"]
GITHUB_ACTIONS = 15368  # the id of the app that reports the results of workflows


def git(*arguments):
    return subprocess.run(["git", *arguments], check=True, capture_output=True).stdout.decode("utf-8", "replace")


def files(commit):
    """Every file in a commit, with its mode and the hash of its content."""
    entries = (entry.split("\t", 1) for entry in git("ls-tree", "-r", "-z", commit).split("\0") if entry)
    return {path: details for details, path in entries}


def locked(commit):
    """The files that a commit's own list locks, with everything that the Lean files among them import."""
    everything = files(commit)
    lines = [line.strip() for line in git("show", f"{commit}:{LIST}").splitlines()] if LIST in everything else []
    listed = [line for line in lines if line and not line.startswith("#")]
    waiting = [path for path in everything if any(path == line or line.endswith("/") and path.startswith(line) for line in listed)]
    found = {}
    while waiting:
        path = waiting.pop()
        if path in found:
            continue
        found[path] = everything[path]
        if path.endswith(".lean"):
            for module in re.findall(r"\bimport\s+(?:all\s+)?([^\s]+)", git("show", f"{commit}:{path}")):
                if module.startswith(("/-", "--")):
                    sys.exit(f"{path} has a comment inside an import, so what it imports can't be read.")
                # Any file that Lean could take for this module, wherever it is.
                name = re.sub("[«»]", "", module).replace(".", "/") + ".lean"
                waiting += [other for other in everything if other == name or other.endswith("/" + name)]
    return found


def api(path):
    return json.loads(subprocess.run(["gh", "api", path], check=True, capture_output=True).stdout)


def approved_before(repository, main, head, name):
    """Whether Anthony approved exactly this change on an earlier commit of the pull request."""
    for commit in git("rev-list", f"{main}..{head}").split():
        runs = api(f"repos/{repository}/commits/{commit}/check-runs?check_name={name.replace(' ', '%20')}&filter=all")["check_runs"]
        if any(run["app"]["id"] == GITHUB_ACTIONS and run["name"] == name and run["conclusion"] == "success" for run in runs):
            return True
    return False


def section(body, heading):
    match = re.search(rf"^##\s+{re.escape(heading)}\s*$(.*?)(?=^##\s|\Z)", body, re.M | re.S | re.I)
    return re.sub(r"<!--.*?-->", "", match.group(1), flags=re.S).strip() if match else ""


def quoted(text):
    """Text written by whoever asks for the change, set so that it can't hide or imitate what comes after it."""
    return "\n".join("> " + line for line in text.replace("<", "\\<").splitlines())


def show(main, head, before, after):
    """The change to every locked file, and the whole of any file that becomes locked without changing."""
    changed = sorted(path for path in before.keys() | after.keys() if before.get(path) != after.get(path))
    text = git("diff", "--no-renames", "--text", "--no-ext-diff", main, head, "--", *(f":(literal){path}" for path in changed))
    for path in changed:
        if path not in after and path in files(head):
            text += f"\nNo longer locked: {path!r}\n"
        elif path not in before and path in files(main):
            text += f"\nLocked from now on: {path!r}\n"
            if files(main)[path] == after[path]:
                text += git("show", f"{head}:{path}")
    fence = "`" * (3 + max(map(len, re.findall("`+", text)), default=0))
    return f"{fence}diff\n{text}\n{fence}\n"


def main_program():
    repository, number, head = os.environ["REPOSITORY"], os.environ["NUMBER"], os.environ["HEAD"]
    main = git("rev-parse", "refs/remotes/origin/main").strip()
    if subprocess.run(["git", "merge-base", "--is-ancestor", main, head]).returncode != 0:
        sys.exit("This branch doesn't contain the latest main. Merge main into it and push.")
    before, after = locked(main), locked(head)
    needed, name = "false", "Nothing to approve"
    if before != after:
        content = json.dumps([before, after], sort_keys=True)
        name = "Anthony approves change " + hashlib.sha256(content.encode()).hexdigest()[:20]
        if approved_before(repository, main, head, name):
            print("Anthony has already approved exactly this change.")
        else:
            pull = api(f"repos/{repository}/pulls/{number}")
            case = {heading: section(pull["body"] or "", heading) for heading in HEADINGS}
            missing = [heading for heading, text in case.items() if not text]
            if missing:
                sys.exit("This changes something that only Anthony can change: "
                         + ", ".join(sorted(p for p in before.keys() | after.keys() if before.get(p) != after.get(p)))
                         + ". Before Anthony is asked, the description of the pull request must make the case, in plain language, under "
                         + " and ".join(f'"## {heading}"' for heading in missing) + ". Then run this again.")
            needed = "true"
            summary = (f"# Approve this change?\n\n[Pull request {number}]({pull['html_url']}). "
                       "Approving lets exactly the changes at the end of this page onto main. The quoted parts are the argument for them.\n")
            for heading, text in case.items():
                summary += f"\n## {heading}\n\n{quoted(text)}\n"
            summary += "\n## The exact changes\n\n" + show(main, head, before, after)
            if len(summary.encode()) > 1_000_000:
                sys.exit("This change is too long for GitHub to show, so Anthony can't check it. Split it up.")
            with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as output:
                output.write(summary)
    else:
        print("Nothing that is locked changes.")
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        output.write(f"needed={needed}\nname={name}\n")


if __name__ == "__main__":
    main_program()
