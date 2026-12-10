# The rank of Hom between ordinary elliptic curves

Rads (@xddddddp) prepared this Lean formalization of [MathOverflow question 236540](https://mathoverflow.net/questions/236540). A. Pacetti posted the dual-isogeny argument there in 2016.

Let $E,F$ be ordinary elliptic curves over the algebraic closure of a finite field. If they are isogenous, the group of geometric homomorphisms has integer rank two. Otherwise its rank is zero.

Given a nonzero isogeny from $E$ to $F$, composition with it embeds the endomorphism group of $E$ into the group of homomorphisms from $E$ to $F$. Composition with its dual gives an embedding in the reverse direction. These two injections give equality of the integer ranks. The ordinary endomorphism group has rank two. When no isogeny exists, zero is the only homomorphism.

`OrdinaryHom.lean` states the geometric Hom group as the points of the target over the function field of the source, modulo constant points. Subtracting the value at the source origin identifies this quotient with pointed morphisms. The proof then descends the five coefficients to a finite field and uses Tau Ceti's ordinary endomorphism theorems. Its final declaration is `OMA.S_mo_236540.main`.

`IntegralComparison.lean` independently proves an explicit additive equivalence with `ℤ × ℤ` from two linear maps whose composites multiply by the same nonzero integer. This file, the split-quotient equivalence, and the finite-field-of-definition argument were checked separately with Mathlib. The full geometric theorem still needs a successful run against the pinned Tau Ceti revision.

## Reproduce the full check

Use Lean as specified in the Tau Ceti checkout (v4.37.0-rc1), Git, Bash and Python 3. From the root of the fork run

```sh
git clone https://github.com/TauCetiProject/TauCeti.git tau
git -C tau checkout 79495949403d3364e5683261eab326029b24eeea
bash research/mo-236540/check.sh tau
```

The checker compiles the theorem and audits its transitive axioms. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. This research branch uses a different Lean environment from the upstream Left to Solve checker.

The [original research note](notes/README.md) is reproduced verbatim. It discusses supersingular twisting endomorphisms, a separate question from the ordinary rank theorem above. For the twisting-endomorphism algorithm see Sarah Arpin, Josep M. Miret, Jordi Pujolàs and Javier Valera, [*Supersingular elliptic curves and twisting endomorphisms*](https://arxiv.org/abs/2606.31687).
