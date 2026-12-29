# Two ternary bonds and one forbidden five-block image

[General mathematical proof](TwoTrits.md) · [Lean scope](LeanScope.md) · [Lean log](lean-checks.txt) · [Finite log](finite-checks.txt) · [Run the classifier](Decision.md) · [中文说明](Result.zh.md)

For product-feasible three-terminal instances with at most two dimension-three edges, the written proof gives an exact criterion at every vertex count. Infeasibility is equivalent to the existence of the specified five-block image. The new Lean files separately establish the combinatorial reduction and the final interface contraction.

## The six-vertex study

An AI-developed finite study of the [five-block question](../../paper/NextQuestion.zh.md). It uses the ordinary exact-contraction model and A, B, C notation of the [pinned manuscript](https://github.com/gyx267/z4-tree-wiring-lean/blob/52078ec24923f369dac5eb1a230766bcb85e6aa2/paper/ThreeTerminalD4.revised.md). All claims of impossibility use the five-vertex theorem or the product cuts. The computation never interprets failed searches for tables as algebraic obstructions.

### What was counted

The marked vertices are A, B, C and the helpers are X, Y, Z. There is one width on each unordered vertex pair in this order.

~~~text
AB AC AX AY AZ BC BX BY BZ CX CY CZ XY XZ YZ
~~~

Width one denotes an absent wire. Exactly two of the 15 entries are 3. The others belong to {1,2,4}. These are **labeled simple width profiles**. The counts do not count distinct splittings of a bundled edge, parallel wire names, loops or arbitrary larger widths. A binary baseline replaces 3 by 2. Its lane counts on widths 1, 2, 3, 4 are respectively 0, 1, 1, 2.

| First decisive test | Labeled profiles | Disposition |
|---|---:|---|
| Some two-block product below 4 | 8,404,632 | Impossible by necessity |
| All two-block products pass, some three-block product below 16 | 316,575 | Impossible by necessity |
| Both tests pass also at the binary baseline | 158,566,527 | Fits by the binary theorem and padding |
| Product tests pass, baseline fails, explicit tables supplied | 115,641 | Fits by a unique-witness indicator construction |
| Product tests pass, baseline fails, five-block fold supplied | 540 | Impossible by folding into C |
| **Total** | **167,403,915** | **105 times 3 to the power 13** |

Here a two-block cut separates the marks and a three-block cut puts one mark in each block. The first two counts use the order shown. No individual table constructions are stored for the large baseline class. For the 116,181 critical cases we use the product of the two permutation groups on marks and on helpers. There are 3,756 orbits. They consist of **3,738 constructive orbits** and **18 negative orbits**. The latter have 2, 4 or 10 valid maps per representative. Every dominated image in this census has exactly the dimensions of C.

## How to reproduce it

Run these commands from this directory with a C++17 compiler and Python 3.10 or later. The Python scripts require only the standard library and must run with assertions enabled. Use a fresh output directory. The optional compiler flag `-march=native` accelerates the integer popcounts on supported CPUs.

~~~bash
out=$(mktemp -d)
g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic census.cpp -o "$out/census"
"$out/census" "$out/critical.txt"
python3 -B six.py "$out/six.tsv" --all-critical "$out/critical.txt"
cmp six.tsv "$out/six.tsv"
python3 -B verify.py six.tsv --all-critical "$out/critical.txt"
~~~

For a short check, `python3 -B verify.py` checks the supplied certificates and the digest of the expanded critical slice without recomputing the complete universe. See [recorded output](finite-checks.txt). The C++ program uses the GCC/Clang popcount builtin.

1. [census.cpp](census.cpp) chooses each trit pair, each subset of active remaining edges and every subset of those to double. It tests all 24 possible separating two-block cuts and 27 possible ordered three-block cuts, stopping at a disqualifying cut. If the lane sum is $s$ and $t$ trits cross, the product is $2^s(3/2)^t$. A two-cut needs $s\ge2$. For a three-cut, $s\ge4$ suffices, $s\le2$ fails and $s=3$ succeeds exactly when both trits cross.
2. [six.py](six.py) starts independently from a failing baseline partition on a product-feasible instance. Every block has lane boundary at least two, and the sum of its three boundaries counts each crossing lane twice. Thus there are three lanes, exactly one between each pair of blocks. Their dimensions are 3, 3, 2. The script generates these placements, assigns all internal widths, deduplicates and checks literal products. Its sorted list matches the C++ output byte for byte.
3. [verify.py](verify.py) reads [six.tsv](six.tsv) without importing either generator. It checks each representative's literal products, the baseline failure, canonical form and orbit size, disjointness and the complete orbit expansion. For each representative it tries every surjection to five labeled blocks with the three terminals mapped bijectively to A, B, C. The two remaining block names must both occur among the three helpers. There are $6(5^3-2\cdot4^3+3^3)=144$ maps. Every grouped dimension is a product. Missing pairs in C have capacity one.
4. In the constructive cases the checker contracts masks over the nonnegative integers with no cancellation. For each representative all 64 physical entries were checked, 239,232 entries in total. Each diagonal coefficient is one, so there is a unique internal assignment for each common letter. Each off-diagonal coefficient is zero. The masks work over every commutative unital ring.

## Certificate format

The first two TSV columns are the 15-digit width word and the orbit size. A `fold` record contains the six block names in vertex order ABCXYZ. Each block may be disconnected. The capacity vector on AX, AY, XY, BC, BX, CY in C is 2, 2, 2, 2, 3, 3. Padding and [the five-vertex obstruction](https://github.com/gyx267/z4-tree-wiring-lean/blob/9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e/finite-graph/trit-cut-obstruction/TritObstruction.lean#L136) certify impossibility over every nontrivial commutative ring with identity.

A `pair` or `parity` record has fifteen consecutive four-digit words. Word $e$ records the edge label for each of the four letters, indexed from zero. At a terminal accept the incident tuple of the supplied physical letter. At each helper accept the **set** of the four projected tuples, collapsing duplicate rows. All other entries vanish. Joining compatible rows counts the exact contraction because each compatible choice fixes every internal edge and vice versa. The two tags describe how the central block was constructed. The checker needs only the tables. The parity fallback is unused in this six-vertex file.

For example, `111141132221231` has fold `BCAXYB`. Its first two original terminals go to blocks B and C, its third to A, and the last helper joins B. The resulting nonunit widths are exactly those in C. A reader can inspect a single constructive record by passing its width tuple and last column to `verify.contract`.

The independent scripts and the TSV are finite evidence. They do not constitute a formal proof for arbitrarily many vertices, a new proof of the five-vertex obstruction, or a priority claim.
