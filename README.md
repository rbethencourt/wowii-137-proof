# Proof of Written on the Wall II, Conjecture 137

**Author:** Ryan Bethencourt (`@rbethencourt`)
**Target:** `WrittenOnTheWallII.GraphConjecture137.conjecture137` in `google-deepmind/formal-conjectures` (commit `9c07ad104a66d835e6318480010d5c17f940adec`).

## Theorem

For every finite simple connected graph $G$ on $n \ge 2$ vertices,
$$\frac{4}{p(\overline{G})} \le \mathrm{path}(G),$$
where $\mathrm{path}(G)$ is the order of a largest induced path of $G$ and $p(\overline{G})$ is the path covering number of $\overline{G}$.

## Proof

1. Since $G$ is connected and nontrivial, $G$ contains an edge, so $\mathrm{path}(G) \ge 2$.
2. If $p(\overline{G}) \ge 2$, then $4 / p(\overline{G}) \le 2 \le \mathrm{path}(G)$.
3. If $p(\overline{G}) = 1$, then $\overline{G}$ has a Hamiltonian path and is therefore connected. By a self-contained Lean 4 proof of **Seinsche's Theorem (1974)**, any finite nontrivial graph $G$ with both $G$ and $\overline{G}$ connected contains an induced $P_4$, giving $\mathrm{path}(G) \ge 4$.

Verified with zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, and 6-kernel `lake comparator --paranoid`.
