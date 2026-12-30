# The pieces of french

Written by run.py. 11 pieces, 8 arrows, 4 levels.

1. `endings for -er`
2. `forms of aller`
3. `forms of être`
4. `copy a letter`
5. `present(s, V, F), V[4] = 'r', V[3] = 'e', V[2] = 'l', V[1] = 'l', V[0] = 'a', V[5] = '_' ==> aller(s, F[0])` after 2
6. `present(s, V, F), V[3] = 'e', V[2] = 'r', V[1] = 't', V[0] = 'ê' ==> etre(s, F[0])` after 3
7. `regular(s, V, F, i), V[i+2] != '_' ==> letter(V[i], F[i])` after 4
8. `regular(s, V, F, i), V[i] = 'e', V[i+1] = 'r', V[i+2] = '_' ==> ending(s, F[i], F[i+1], F[i+2])` after 1
9. `regular(s, V, F, i), V[i+2] != '_' ==> regular(s, V, F, i+1)` after 7, 8
10. `present(s, V, F), V[0] != 'a', V[0] != 'ê' ==> regular(s, V, F, 0)` after 9
11. `present(s, V, F), V[0] = 'a', V[1] != 'l' ==> regular(s, V, F, 0)` after 9
