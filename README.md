# A sharp bound on total domination in trees

**Written on the Wall II #365** · Akmal Bakhodirov ([s0me2](https://github.com/s0me2))

[Read the two-page proof](paper/wow365.pdf) · [Read the Lean statements](formalization/Challenge.lean) · [Run the checks](#verify-locally)

A total dominating set gives every vertex a selected neighbor, including
the selected vertices themselves. For a finite simple tree $T$ on at least three
vertices, write $\gamma_t(T)$ for the minimum size of such a set. Let $A$ count
the supports with no support neighbor (a support is a neighbor of a leaf), and
let $B$ count the edges whose endpoints both have degree two.

[Conjecture 365](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json)
asks for the lower bound $A+B/3$. The counting proof gives

$$
\gamma_t(T) \ge A + \frac{B+1}{3}.
$$

Equality before rounding occurs exactly on the paths with five and eight vertices.

### Count it on a five-vertex path

```mermaid
flowchart LR
    v1(("1")) --- v2(("2")) --- v3(("3")) --- v4(("4")) --- v5(("5"))
    classDef support fill:#dbeafe,stroke:#2563eb,color:#172554,stroke-width:2px
    class v2,v4 support
    linkStyle 1,2 stroke:#b45309,stroke-width:3px
```

- **Blue vertices 2 and 4** each have a leaf neighbor and neither has a support neighbor, so $A=2$.
- **Amber edges 2–3 and 3–4** join degree-two vertices, so $B=2$.
- **Select 2, 3, and 4.** The endpoints see a selected neighbor, and the three selected vertices see one another along the path. The bound gives $2+(2+1)/3=3$, so three is optimal.

<details>
<summary>See the equality examples and why the constants are sharp</summary>

| Tree | $A$ | $B$ | $\gamma_t$ |
| --- | ---: | ---: | ---: |
| Five-vertex path | 2 | 2 | 3 |
| Eight-vertex path | 2 | 5 | 4 |
| Center with one leaf and $m$ length-five arms, $m\ge2$ | $m+1$ | $3m$ | $2m+2$ |

The five-vertex path rules out increasing the additive $1$ in the numerator.
On the arm family, $(\gamma_t-A)/B=(m+1)/(3m)$ tends to $1/3$, so any larger
coefficient in the original bound fails for a sufficiently large $m$.

</details>

## Follow the proof in Lean

[Challenge.lean](formalization/Challenge.lean) defines the quantities and states the claims.
[Solution.lean](formalization/Solution.lean) exports the proofs from [Wow365.lean](formalization/Wow365.lean).
[comparator.json](formalization/comparator.json) lists the declarations that Comparator checks.

<details>
<summary>Find a theorem by name</summary>

The declarations below are in the `Wow365` namespace.

| Result | Lean declaration |
| --- | --- |
| Original and strengthened rational bounds | `conjecture365`, `stronger` |
| Equality up to graph isomorphism | `stronger_eq_iff` |
| Optimality over real coefficients and additive parameters | `coefficient_optimal`, `additive_optimal` |
| Tripled bound for every total dominating set, with an extra unit per selected leaf and two per selected vertex of degree at least three outside the isolated supports | `totalDominating_bound_with_selected_degrees` |
| At equality in the tripled bound without the extra terms, every vertex has degree one or two and the selected set has size at most twice the isolated support count | `degree_one_or_two_of_totalDominating_eq`, `card_le_twice_isolatedSupports_of_totalDominating_eq` |
| Arm-family adjacency, tree property, and counts | `armAdjacent_irrefl`, `armTree_isTree`, `armTree_measurements` |

The paper also derives a bound involving non-isolated supports and discusses equality after rounding.

</details>

## Verify locally

Use [Elan](https://github.com/leanprover/elan) for the pinned Lean toolchain.
Comparator also needs Python 3 and Bubblewrap on Linux with unprivileged
user namespaces enabled. Run from the repository root.

```sh
cd formalization
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic \
  Mathlib.Combinatorics.SimpleGraph.Hasse \
  Mathlib.Algebra.Order.Archimedean.Real.Basic
lake build
lake build Challenge
./verify/comparator.sh
```

The Challenge build emits deliberate `sorry` warnings. Comparator compares
its statements with the proved declarations and replays the solution through
Lean, NanoDa, and con-ron. The permitted axioms are `propext`,
`Classical.choice`, and `Quot.sound`.

<details>
<summary>Rebuild the PDF</summary>

With TeX Live and the packages imported by [the source](paper/wow365.tex),
run both passes:

```sh
cd paper
pdflatex -halt-on-error -interaction=nonstopmode wow365.tex
pdflatex -halt-on-error -interaction=nonstopmode wow365.tex
```

</details>

## Palomar submission paths

Set the Lean project directory to `formalization` and the repository-relative
metadata path to `formalization.yaml`. Leave the Comparator path override
blank. Palomar will use `formalization/comparator.json`.

The results were developed in collaboration with generative AI, which assisted
mathematical exploration, proof development, and Lean formalization.
See [formalization.yaml](formalization.yaml) for provenance and review status.
The code is licensed under [Apache-2.0](LICENSE).
