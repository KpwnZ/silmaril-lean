# Exact binary lambda term counts

The source is Katarzyna Grygiel and Pierre Lescanne, *Counting Terms in
the Binary Lambda Calculus*, arXiv:1401.0379v1, 2 January 2014. The SHA-256
of the reviewed v1 PDF is
`bbc3c6ffec01b97a2375cf24ee4acac44c1fd3be32e7f8aa2741d50ee2bc2550`.
[arXiv record](https://arxiv.org/abs/1401.0379v1) · [PDF](https://arxiv.org/pdf/1401.0379v1)

## Conventions and results

- **§2, bit length.** The paper's one-based index $i$ is Lean's
  `Term.var (i - 1)`. Its code is $i$ ones followed by a zero, so a
  zero-based index $j$ costs $j+2$ bits. Both abstraction and application
  cost two header bits. The checked size is `(encode t).length`.
  [Codec definitions](../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Defs.lean)
- **§4, fixed context.** The formula (2) counts terms that fit under
  $m$ fixed outer binders, as expressed by `WellScoped m`. The paper's
  phrase “at most $m$ distinct free indices” can also describe a different
  count. For example, `Term.var 1` uses one free index but requires two
  available binders. At total length $n+2$, the variable case is
  `Term.var n` and contributes one exactly when $n<m$, equivalently
  $m \ge n+1$. An abstraction uses a body of length $n$ at depth $m+1$.
  An application uses an ordered pair at depth $m$ with lengths $k$
  and $n-k$, for each $0 \le k \le n$. The encoding length of the left
  subterm identifies its split uniquely. Lean proves membership in this
  partition, absence of duplicates, and the sum of the branch cardinalities.
  [Counting theorems](../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Counting/Thms.lean)
- **§5, unrestricted terms.** Every term of length $n$ fits under
  $n-1$ outer binders, using natural-number subtraction. The resulting
  unrestricted count satisfies the recurrence with variable contribution one.
  Lean checks both tables in the paper at bit lengths 0–19, together with
  the context boundary at length 3.
  [Checked examples](../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Counting/Examples.lean)
- **§7, unranking computability.** `unrank` takes a zero-based
  `Fin (count m n)` and indexes the verified list. The order is
  abstraction, applications by increasing left size and then left and
  right rank, and variable. Lean proves that every eligible term occurs
  at a rank and that distinct ranks have distinct encodings. At total
  length $n$, the variable threshold is $m \ge n-1$, as in Figure 3.
  The application's prose condition prints $m \ge n+1$ at that same
  total length. Figure 3 uses quotient and remainder by the right
  block's count for the ordered pair, where the prose refers to Cantor
  pairing. The implementation materializes the list for unranking.
  [Counting definitions](../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Counting/Defs.lean)

The checked scope is the finite BLC counts and list-based unranking above.
Generating functions, analytic and asymptotic results, alternative size
models, combinatory logic, direct unranking by block offsets, sampling, and
typability are outside this check.

```sh
lake build --wfail +Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Examples
scripts/check-layout.sh
```
