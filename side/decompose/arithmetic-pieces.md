# The pieces of arithmetic

Written by run.py. 206 pieces, 426 arrows, 20 levels.

1. `filled(a, b), to find b`
2. `same(a, b), to find b`
3. `more(a, b, c), to find c`
4. `sums of digits`
5. `differences: 15 - 8`
6. `tens(a, b, c), to find b, c`
7. `tens(a, b, c), to find a`
8. `short(a, b, c), to find c`
9. `times tables`
10. `which digit is larger`
11. `is it 5 or more?`
12. `strip(R, Z, K), top(K, i) ==> Z[i+1] = '_'`
13. `lead(R, Z, i), R[i] = 0, i != 0 ==> Z[i] = '_'`
14. `lead(R, Z, 0), R[0] = 0 ==> Z[0] = 0`
15. `zeros(W, i), i != 0 ==> W[i-1] = 0`
16. `total(X, Y, S, Z, j), Y[j+1] != '_' ==> C~45[0] = 0`
17. `decide(X, Y, r, i, e, s), s = '<' ==> r = '<'`
18. `decide(X, Y, r, i, e, s), s = '>' ==> r = '>'`
19. `decide(X, Y, r, e, e, s), s = '=' ==> r = '='`
20. `start(X, Y, S, R, i), X[i+1] = '_' ==> N[1] = '_'`
21. `shift(V, N), V[0] = 0, V[1] = '_' ==> N[1] = '_'`
22. `judge(N, Y, q, V, r), r = '<' ==> q = 0`
23. `found(N, D, Q, R, F, c), c = '=', R[0] = 0, R[1] = '_' ==> entry(F, D)`
24. `found(N, D, Q, R, F, c), c = '>', R[0] = 0, R[1] = '_' ==> entry(F, D)`
25. `found(N, D, Q, R, F, c), c = '>', R[0] = 0, R[1] = '_' ==> entry(F, Q)`
26. `prime(N, a), N[0] = 1, N[1] = '_' ==> a = 'no'`
27. `verdict(N, D, R, a, c), c = '<' ==> a = 'yes'`
28. `verdict(N, D, R, a, c), c != '<', R[0] = 0, R[1] = '_' ==> a = 'no'`
29. `round(N, P, Z), P[i] = 1, i != 0 ==> U[i+1] = '_'`
30. `right(N, Z, 0, m) ==> Z[m-1] = '_'`
31. `end(Z, N, D, m, k), Z[m-1] != '_' ==> D[k] = 0`
32. `group26(v1, v4, v5) ==> v3[0] = 0`
33. `group25(v0, v7) ==> v1[0] = 2`
34. `group25(v0, v7) ==> v1[1] = '_'`
35. `group14(v0, v1, v2) ==> zeros(v0, v2)`
36. `group9(v0, v1) ==> v0[v1] = 1`
37. `group9(v0, v1) ==> v0[v1+1] = '_'`
38. `group5(v0, v2, v3, v4, v5, v6) ==> v0[0] = 0`
39. `zeros(W, i), i != 0 ==> zeros(W, i-1)` after 15
40. `level(X, Y, r, i, e), X[i+1] = '_', Y[i+1] = '_' ==> decide(X, Y, r, i, e, s~21)` after 1, 10, 17, 18, 19
41. `factors(N, F) ==> group9(D, 0)` after 36, 37
42. `found(N, D, Q, R, F, c), c = '>' ==> group9(I, 0)` after 36, 37
43. `end(Z, N, D, m, k), Z[m-1] = '_' ==> group9(D, k)` after 36, 37
44. `group29(v3, v8, v13) ==> group9(v0, 0)` after 36, 37
45. `fill(X, P, K), used(K, i) ==> filled(X[i], P[i])` after 1
46. `column(P, Q, K, R), used(K, i) ==> more(Q[i], K[i], w)` after 3
47. `column(P, Q, K, R), used(K, i) ==> short(R[i], w, K[i+1])` after 8
48. `column(P, Q, K, R), used(K, i) ==> sum(w, P[i], u)` after 4
49. `column(P, Q, K, R), used(K, i) ==> sum(w, P[i], u)` after 5
50. `column(P, Q, K, R), used(K, i) ==> tens(u, K[i+1], R[i])` after 6
51. `column(P, Q, K, R), used(K, i) ==> tens(u, K[i+1], R[i])` after 7
52. `tail(R, Z, i) ==> same(R[i], Z[i])` after 2
53. `copy(A, B, i) ==> same(A[i], B[i])` after 2
54. `along(X, Y, j, C, W, i, m), X[i] != '_' ==> more(t, k, C[i+1])` after 3
55. `along(X, Y, j, C, W, i, m), X[i] != '_' ==> sum(o, C[i], u)` after 4
56. `along(X, Y, j, C, W, i, m), X[i] != '_' ==> tens(u, k, W[m])` after 6
57. `along(X, Y, j, C, W, i, m), X[i] != '_' ==> times(X[i], Y[j], t, o)` after 9
58. `along(X, Y, j, C, W, i, m), X[i] = '_' ==> same(C[i], W[m])` after 2
59. `level(X, Y, r, i, e), X[i+1] = '_', Y[i+1] = '_' ==> digits(a~21, b~21, s~21)` after 10
60. `level(X, Y, r, i, e), X[i+1] = '_', Y[i+1] = '_' ==> filled(X[i], a~21)` after 1
61. `level(X, Y, r, i, e), X[i+1] = '_', Y[i+1] = '_' ==> filled(Y[i], b~21)` after 1
62. `decide(X, Y, r, i, e, s), s = '=', i != e ==> digits(a~22, b~22, s~22)` after 10
63. `decide(X, Y, r, i, e, s), s = '=', i != e ==> filled(Y[i-1], b~22)` after 1
64. `decide(X, Y, r, i, e, s), s = '=', i != e ==> filled(X[i-1], a~22)` after 1
65. `up(V, N, i) ==> same(V[i], N[i+1])` after 2
66. `judge(N, Y, q, V, r), r != '<' ==> more(p, 1, q)` after 3
67. `worth(N, P, Z), P[i] = 1 ==> same(N[i], W[i])` after 2
68. `round(N, P, Z), P[i] = 1, i != 0 ==> filled(N[i-1], b)` after 1
69. `round(N, P, Z), P[i] = 1, i != 0 ==> half(b, U[i])` after 11
70. `right(N, Z, i, m) ==> filled(N[i], Z[m])` after 1
71. `left(N, Z, i, m) ==> same(N[i], Z[m])` after 2
72. `lift(Z, N, m, i) ==> same(Z[m], N[i])` after 2
73. `group30(v0, v1, v2, v6, v7, v8, v9) ==> same(v6[v9], v0[0])` after 2
74. `lead(R, Z, i), R[i] != 0 ==> tail(R, Z, i)` after 52
75. `tail(R, Z, i), i != 0 ==> tail(R, Z, i-1)` after 52
76. `copy(A, B, i), A[i] != '_' ==> copy(A, B, i+1)` after 53
77. `level(X, Y, r, i, e), X[i+1] != '_' ==> level(X, Y, r, i+1, e)` after 40, 59, 60, 61
78. `decide(X, Y, r, i, e, s), s = '=', i != e ==> decide(X, Y, r, i-1, e, s~22)` after 17, 18, 19, 62, 63, 64
79. `up(V, N, i), V[i] != '_' ==> up(V, N, i+1)` after 65
80. `round(N, P, Z), P[i] = 1, i != 0 ==> zeros(H, i)` after 39
81. `round(N, P, Z), P[i] = 1, i != 0 ==> zeros(U, i)` after 39
82. `right(N, Z, i, m), i != 0 ==> right(N, Z, i-1, m-1)` after 30, 70
83. `left(N, Z, i, m), N[i] != '_' ==> left(N, Z, i+1, m+1)` after 71
84. `group5(v0, v2, v3, v4, v5, v6) ==> column(v2, v3, v0, v4)` after 46
85. `group4(v0, v1, v2, v3, v4, v5, v6) ==> fill(v0, v1, v2)` after 45
86. `group4(v0, v1, v2, v3, v4, v5, v6) ==> fill(v3, v4, v2)` after 45
87. `strip(R, Z, K), top(K, i) ==> lead(R, Z, i)` after 74
88. `lead(R, Z, i), R[i] = 0, i != 0 ==> lead(R, Z, i-1)` after 13, 74, 75
89. `total(X, Y, S, Z, j), Y[j+1] = '_' ==> copy(S, Z, 0)` after 76
90. `level(X, Y, r, i, e), Y[i+1] != '_' ==> level(X, Y, r, i+1, e)` after 77
91. `next(X, Y, S, R, V, 0) ==> copy(V, R, 0)` after 76
92. `shift(V, N), V[0] != 0 ==> up(V, N, 0)` after 79
93. `shift(V, N), V[1] != '_' ==> up(V, N, 0)` after 79
94. `judge(N, Y, q, V, r), r = '<' ==> copy(N, V, 0)` after 76
95. `judge(N, Y, q, V, r), r != '<' ==> level(M, Y, r~40, 0, 0)` after 77
96. `euclid(R, Y, G), R[0] = 0, R[1] = '_' ==> copy(Y, G, 0)` after 76
97. `round(N, P, Z), P[i] = 1, i != 0 ==> copy(N, H, i)` after 76
98. `value(T, V), whole(T, 0, j, A), T[j+1] = '_' ==> copy(A, V, 0)` after 76
99. `todecimal(N, P, Z), P[k] = 1 ==> left(N, Z, k+1, 1)` after 83
100. `todecimal(N, P, Z), P[k] = 1 ==> right(N, Z, k, 0)` after 82
101. `group30(v0, v1, v2, v6, v7, v8, v9) ==> level(v0, v1, v4, 0, 0)` after 77
102. `group21(v0, v1, v4) ==> level(v2, v1, v5, 0, 0)` after 77
103. `group13(v0, v1, v7) ==> level(v5, v1, v6, 0, 0)` after 77
104. `over(X, Y, K), used(K, i), X[i+1] = '_', Y[i+1] = '_', K[i+1] = 0 ==> top(K, i)` after 12, 87
105. `along(X, Y, j, C, W, i, m), X[i] = '_' ==> top(W, m)` after 12, 14, 87, 88
106. `compare(X, Y, r) ==> level(X, Y, r, 0, 0)` after 78, 90
107. `comparedecimals(X, Y, r) ==> level(X, Y, r, 0, -2)` after 78, 90
108. `divide(X, Y, Q, R) ==> strip(v2_, Q, v2_)` after 12, 14, 87, 88
109. `start(X, Y, S, R, i), X[i+1] = '_' ==> top(S, i)` after 12, 14, 87, 88
110. `next(X, Y, S, R, V, i), i != 0 ==> shift(V, N)` after 92
111. `worth(N, P, Z), P[i] = 1 ==> top(W, i)` after 12, 14, 87, 88
112. `comparefractions(A, B, C, D, r) ==> level(E, F, r, 0, 0)` after 78, 90
113. `fromdecimal(Z, P, Q) ==> strip(M, N, M)` after 12, 14, 87, 88
114. `lift(Z, N, m, i), Z[m+1] = '_' ==> top(N, i)` after 12, 14, 87, 88
115. `group14(v0, v1, v2) ==> strip(v0, v1, v0)` after 12, 14, 87, 88
116. `group4(v0, v1, v2, v3, v4, v5, v6) ==> strip(v5, v6, v2)` after 12, 87
117. `add(X, Y, Z) ==> group4(Y, v1_, v2_, X, v4_, v5_, Z)` after 85, 86, 116
118. `subtract(X, Y, Z) ==> group4(X, v1_, v2_, Y, v4_, v5_, Z)` after 14, 85, 86, 88, 116
119. `over(X, Y, K), used(K, i), X[i+1] != '_' ==> used(K, i+1)` after 45, 46, 75, 104
120. `used(K, i), K[i+1] = 1 ==> used(K, i+1)` after 45, 46, 75, 104
121. `total(X, Y, S, Z, j), Y[j+1] != '_' ==> group14(W~45, R, j+1)` after 35, 39, 115
122. `along(X, Y, j, C, W, i, m), X[i] != '_' ==> along(X, Y, j, C, W, i+1, m+1)` after 54, 55, 56, 57, 58, 105
123. `judge(N, Y, q, V, r), r != '<' ==> group4(Y, Q~35, K~35, N, R~35, P~35, M)` after 14, 85, 86, 88, 116
124. `worth(N, P, Z), P[i] = 1 ==> group14(W, Z, i)` after 35, 39, 115
125. `subtractfractions(A, B, C, D, P, Q) ==> group4(F, Q~37, K~37, E, R~37, P~37, N)` after 14, 85, 86, 88, 116
126. `lift(Z, N, m, i), Z[m+1] != '_' ==> lift(Z, N, m+1, i+1)` after 72, 114
127. `group26(v1, v4, v5) ==> group14(v0, v1, 0)` after 35, 115
128. `group11(v0, v3, v6) ==> group4(v0, v1, v2, v3, v4, v5, v6)` after 85, 86, 116
129. `group5(v0, v2, v3, v4, v5, v6) ==> over(v5, v6, v0)` after 45, 46, 104
130. `group5(v0, v2, v3, v4, v5, v6) ==> used(v0, 0)` after 45, 46, 104
131. `add(X, Y, Z) ==> group5(v2_, v4_, v1_, v5_, X, Y)` after 38, 48, 50, 84, 129, 130
132. `over(X, Y, K), used(K, i), Y[i+1] != '_' ==> used(K, i+1)` after 119, 120
133. `total(X, Y, S, Z, j), Y[j+1] != '_' ==> along(X, Y, j+1, C~45, W~45, 0, j+1)` after 122
134. `judge(N, Y, q, V, r), r != '<' ==> group5(K~35, P~35, Q~35, R~35, N, Y)` after 14, 38, 47, 49, 51, 84, 88, 119, 120, 129, 130
135. `end(Z, N, D, m, k), Z[m-1] = '_' ==> lift(Z, N, m, 0)` after 126
136. `group26(v1, v4, v5) ==> along(v4, v5, 0, v3, v0, 0, 0)` after 122
137. `group11(v0, v3, v6) ==> group5(v2, v1, v4, v5, v0, v3)` after 38, 48, 50, 84, 129, 130
138. `subtract(X, Y, Z) ==> group5(v2_, v5_, v4_, v1_, X, Y)` after 14, 38, 47, 49, 51, 84, 88, 129, 130, 132
139. `multiply(X, Y, Z), Y[1] = '_' ==> group26(Z, X, Y)` after 32, 127, 136
140. `multiply(X, Y, Z), Y[1] != '_' ==> group26(S, X, Y)` after 32, 127, 136
141. `total(X, Y, S, Z, j), Y[j+1] != '_' ==> group11(S, R, V)` after 14, 128, 132, 137
142. `judge(N, Y, q, V, r), r != '<' ==> judge(M, Y, p, V, r~40)` after 22, 66, 94, 95, 123, 134
143. `found(N, D, Q, R, F, c), c = '>' ==> group11(D, I, E)` after 128, 137
144. `round(N, P, Z), P[i] = 1, i != 0 ==> group11(H, U, Z)` after 14, 88, 128, 132, 137
145. `whole(T, i, j, A), T[j+1] = '+', term(T, j+2, k, B) ==> add(A, B, C)` after 14, 117, 131, 132
146. `subtractfractions(A, B, C, D, P, Q) ==> group5(K~37, P~37, Q~37, R~37, E, F)` after 14, 38, 47, 49, 51, 84, 88, 129, 130, 132
147. `toimproper(W, A, B, N) ==> group11(v0_, A, N)` after 14, 128, 132, 137
148. `end(Z, N, D, m, k), Z[m-1] != '_' ==> end(Z, N, D, m-1, k+1)` after 31, 43, 135
149. `group29(v3, v8, v13) ==> add(v3, v0, v6)` after 117, 131
150. `total(X, Y, S, Z, j), Y[j+1] != '_' ==> total(X, Y, V, Z, j+1)` after 16, 89, 121, 133, 141
151. `whole(T, i, j, A), T[j+1] = '-', term(T, j+2, k, B) ==> subtract(A, B, C)` after 118, 138
152. `fromdecimal(Z, P, Q) ==> end(Z, M, D, 0, 0)` after 148
153. `group30(v0, v1, v2, v6, v7, v8, v9) ==> judge(v0, v1, v2, v3, v4)` after 142
154. `multiply(X, Y, Z), Y[1] != '_' ==> total(X, Y, S, Z, 0)` after 150
155. `term(T, i, j, A), T[i-1] = '_' ==> whole(T, i, j, A)` after 98, 145, 151
156. `whole(T, i, j, A), T[j+1] = '+', term(T, j+2, k, B) ==> whole(T, i, k, C)` after 98, 145, 151
157. `whole(T, i, j, A), T[j+1] = '-', term(T, j+2, k, B) ==> whole(T, i, k, C)` after 98, 145, 151
158. `group30(v0, v1, v2, v6, v7, v8, v9) ==> next(v6, v1, v7, v8, v3, v9)` after 73, 91, 101, 110, 153
159. `next(X, Y, S, R, V, i), i != 0 ==> group30(N, Y, S[i-1], X, S, R, i-1)` after 158
160. `lcm(X, Y, L) ==> multiply(Q, Y, L)` after 139, 140, 154
161. `product(T, i, j, A), T[j+1] = '*', single(T, j+2, k, B) ==> multiply(A, B, C)` after 139, 140, 154
162. `comparefractions(A, B, C, D, r) ==> multiply(A, D, E)` after 139, 140, 154
163. `comparefractions(A, B, C, D, r) ==> multiply(C, B, F)` after 139, 140, 154
164. `subtractfractions(A, B, C, D, P, Q) ==> multiply(A, D, E)` after 139, 140, 154
165. `scale(A, B, K, P, Q) ==> multiply(A, K, N)` after 139, 140, 154
166. `toimproper(W, A, B, N) ==> multiply(W, B, v0_)` after 139, 140, 154
167. `group28(v5, v6, v9, v13, v14, v15, v16) ==> multiply(v13, v14, v0)` after 139, 140, 154
168. `group28(v5, v6, v9, v13, v14, v15, v16) ==> multiply(v15, v13, v16)` after 139, 140, 154
169. `start(X, Y, S, R, i), X[i+1] = '_' ==> group30(N, Y, S[i], X, S, R, i)` after 159
170. `addfractions(A, B, C, D, P, Q) ==> toimproper(A, F, D, N)` after 147, 166
171. `start(X, Y, S, R, i), X[i+1] != '_' ==> start(X, Y, S, R, i+1)` after 20, 109, 169
172. `divide(X, Y, Q, R) ==> start(X, Y, v2_, R, 0)` after 171
173. `gcd(X, Y, G) ==> divide(X, Y, v6_, v0_)` after 21, 78, 90, 108, 132, 172
174. `lcm(X, Y, L) ==> divide(X, G, Q, R)` after 21, 78, 90, 108, 132, 172
175. `product(T, i, j, A), T[j+1] = '/', single(T, j+2, k, B) ==> divide(A, B, C, R)` after 108, 132, 172
176. `reduce(A, B, P, Q) ==> divide(B, v1_, Q, v3_)` after 21, 78, 90, 93, 108, 132, 172
177. `reduce(A, B, P, Q) ==> divide(A, v1_, P, v8_)` after 21, 78, 90, 93, 108, 132, 172
178. `tomixed(N, B, W, A) ==> divide(N, B, W, A)` after 21, 78, 90, 93, 108, 132, 172
179. `group21(v0, v1, v4) ==> divide(v0, v1, v2, v3)` after 21, 108, 172
180. `group13(v0, v1, v7) ==> divide(v0, v1, v5, v3)` after 21, 108, 172
181. `gcd(X, Y, G) ==> euclid(v0_, Y, G)` after 96, 173
182. `product(T, i, j, A), T[j+1] = s, s != '*', s != '/' ==> term(T, i, j, A)` after 155, 156, 157, 161, 175
183. `group21(v0, v1, v4) ==> found(v0, v1, v2, v3, v4, v5)` after 23, 24, 25, 42, 102, 143, 179
184. `group13(v0, v1, v7) ==> verdict(v0, v1, v3, v7, v6)` after 27, 28, 44, 103, 149, 180
185. `euclid(R, Y, G), R[0] != 0 ==> gcd(Y, R, G)` after 181
186. `euclid(R, Y, G), R[1] != '_' ==> gcd(Y, R, G)` after 181
187. `found(N, D, Q, R, F, c), c = '>' ==> group21(N, E, F)` after 183
188. `product(T, i, j, A), T[j+1] = '*', single(T, j+2, k, B) ==> product(T, i, k, C)` after 182
189. `product(T, i, j, A), T[j+1] = '/', single(T, j+2, k, B) ==> product(T, i, k, C)` after 182
190. `whole(T, i, j, A), T[i-1] = '(', T[j+1] = ')' ==> single(T, i-1, j+1, A)` after 182
191. `group29(v3, v8, v13) ==> group13(v8, v6, v13)` after 184
192. `lcm(X, Y, L) ==> gcd(X, Y, G)` after 185, 186
193. `factors(N, F) ==> group21(N, D, F)` after 187
194. `verdict(N, D, R, a, c), c != '<', R[0] != 0 ==> group29(D, N, a)` after 191
195. `single(T, i, j, A), T[i-1] = s, s != '*', s != '/' ==> product(T, i, j, A)` after 90, 188, 189, 190
196. `term(T, i, j, A), T[i-1] = '(' ==> whole(T, i, j, A)` after 21, 188, 189, 190
197. `reduce(A, B, P, Q) ==> gcd(A, B, v1_)` after 93, 185, 186
198. `num(T, i, N) ==> single(T, i, i, N)` after 78, 195, 196
199. `scale(A, B, K, P, Q) ==> reduce(N, B, P, Q)` after 176, 177, 197
200. `fromdecimal(Z, P, Q) ==> reduce(N, D, P, Q)` after 176, 177, 197
201. `group28(v5, v6, v9, v13, v14, v15, v16) ==> reduce(v6, v0, v9, v5)` after 176, 177, 197
202. `group25(v0, v7) ==> group13(v0, v1, v7)` after 194
203. `prime(N, a), N[0] != 1 ==> group25(N, a)` after 33, 34, 202
204. `prime(N, a), N[1] != '_' ==> group25(N, a)` after 33, 34, 202
205. `addfractions(A, B, C, D, P, Q) ==> group28(Q, N, P, B, D, C, F)` after 167, 168, 201
206. `subtractfractions(A, B, C, D, P, Q) ==> group28(Q, N, P, B, D, C, F)` after 167, 168, 201
