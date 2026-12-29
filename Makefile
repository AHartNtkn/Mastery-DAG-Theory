# `make -j4` checks the Lean files. Only what has changed is checked again. `make everything` also checks those that take many minutes.
LEAN ?= lean
build := .lean-build
sources := $(wildcard src/lean/*.lean src/lean/*/*.lean examples/*/*.lean)
root = $(if $(filter src/lean/%,$(1)),src/lean,$(patsubst %/,%,$(dir $(1))))
module = $(patsubst $(call root,$(1))/%.lean,%,$(1))
modules := $(foreach source,$(sources),$(call module,$(source)))
slow := AdditionEffort DivisibilityEffort MultiplyingEffort SubtractingEffort WritingSumsEffort ColumnsDraft
imports = $(filter $(modules),$(subst .,/,$(shell sed -n 's/^import \([^ ]*\).*/\1/p' $(1))))

all: $(build)/checked
everything: $(build)/everything

define rule
$(build)/$(call module,$(1)).olean: $(1) $(patsubst %,$(build)/%.olean,$(call imports,$(1)))
	@mkdir -p $$(@D)
	cd $(call root,$(1)) && LEAN_PATH=$(CURDIR)/$(build) $(LEAN) -DwarningAsError=true -o $(CURDIR)/$$@ $(call module,$(1)).lean
endef
$(foreach source,$(sources),$(eval $(call rule,$(source))))

# Nothing may rest on an axiom beyond the three that Lean's own library uses.
define checked
	LEAN_PATH=$(build) $(LEAN) --run check-axioms.lean $(subst /,.,$(1))
	@touch $@
endef
compiled = $(patsubst %,$(build)/%.olean,$(1))
$(build)/checked: check-axioms.lean $(call compiled,$(filter-out $(slow),$(modules)))
	$(call checked,$(filter-out $(slow),$(modules)))
$(build)/everything: check-axioms.lean $(call compiled,$(modules))
	$(call checked,$(modules))

.PHONY: all everything
