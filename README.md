# The Pythagorean theorem in Lean 4, with a human walkthrough

This repository contains a complete, machine-checked proof of the Pythagorean
theorem for right triangles whose vertices have integer coordinates, together
with an explanation for readers who do not know Lean.

The proof uses only the Lean 4 core library. There is no Mathlib dependency, no
`sorry`, and no new axiom.

## Versions and the exact command

| Item | Value |
| --- | --- |
| Lean | `leanprover/lean4:v4.15.0` (see `lean-toolchain`) |
| Mathlib | not used, this development is Mathlib free |
| Check | `lake build` |
| Direct check, without Lake | `lean Pythagoras.lean` |
| Axiom check | `lake env lean Axioms.lean` |

`lake build` compiles `Pythagoras.lean` and exits with status 0. The file has no
imports beyond the prelude, so the build needs no network access and no
dependency download.

`Axioms.lean` prints the axioms each theorem depends on. On this development the
output is `[propext, Quot.sound]` for both `sqLen_add` and `pythagoras`, which are
standard Lean axioms. No `sorryAx` appears, so nothing was proved by `sorry`.
`BUILD.log` records the versions, the file hash and the exact output of all three
commands, on the machine where the proof was checked.

## The statement

A right triangle is placed with its right angle at the origin. The two legs are
vectors

    u = (x1, y1)      v = (x2, y2)

The legs are perpendicular exactly when their dot product is zero:

    u . v = x1 * x2 + y1 * y2 = 0

The third side is `u + v`. Its squared length is `|u|^2 + |v|^2`. That is the
theorem.

```lean
theorem pythagoras (x1 y1 x2 y2 : Int) (h : dot x1 y1 x2 y2 = 0) :
    sqLen (x1 + x2) (y1 + y2) = sqLen x1 y1 + sqLen x2 y2
```

`sqLen` is the squared length of a vector, `x * x + y * y`. Working with the
squared length avoids square roots. In Lean, and in ordinary mathematics, it is
enough: two nonnegative numbers are equal when their squares are equal, and the
squares here are integers.

## How the proof works, step by step

### Step 1: the algebraic identity

For any two integer vectors, perpendicular or not, the squared length of their
sum expands as

    |u + v|^2 = |u|^2 + |v|^2 + 2 * (u . v)

In Lean this is `sqLen_add`:

```lean
theorem sqLen_add (x1 y1 x2 y2 : Int) :
    sqLen (x1 + x2) (y1 + y2) =
      sqLen x1 y1 + sqLen x2 y2 + 2 * dot x1 y1 x2 y2
```

The proof has two parts. First it records that twice the dot product is the dot
product added to itself, which `omega` proves directly:

```lean
  have h2 : 2 * dot x1 y1 x2 y2 = dot x1 y1 x2 y2 + dot x1 y1 x2 y2 := by
    omega
```

Then it unfolds `sqLen` and `dot`, distributes multiplication over addition and
reorders the products, so that both sides list the same monomials. Once the two
sides match term by term, `simp` closes the goal. No step appeals to a theorem
that is already the Pythagorean theorem; the identity is built from the
definitions.

### Step 2: use the right angle

The hypothesis of the theorem says `u . v = 0`. Substituting that into Step 1
removes the cross term:

    |u + v|^2 = |u|^2 + |v|^2

In Lean this is one rewrite and one arithmetic step:

```lean
theorem pythagoras (x1 y1 x2 y2 : Int) (h : dot x1 y1 x2 y2 = 0) :
    sqLen (x1 + x2) (y1 + y2) = sqLen x1 y1 + sqLen x2 y2 := by
  rw [sqLen_add]
  omega
```

`rw [sqLen_add]` replaces the goal with the expanded right-hand side, and `omega`
closes it using `h`.

### Step 3: a concrete check

The file also checks the 3-4-5 triangle, legs `(3, 0)` and `(0, 4)`, whose
hypotenuse squared is 25:

```lean
example : sqLen (3 + 0) (0 + 4) = sqLen 3 0 + sqLen 0 4 := by
  decide
```

`decide` evaluates the claim. This is a sanity check on the definitions, not a
substitute for the general proof.

## How the Lean code maps to the geometry

| Lean code | Geometry |
| --- | --- |
| `dot x1 y1 x2 y2` | `x1 * x2 + y1 * y2`, the dot product of the two legs |
| `sqLen x y` | `x * x + y * y`, the squared length of a vector |
| `(x1 + x2, y1 + y2)` | the third side, the sum of the two leg vectors |
| `h : dot ... = 0` | the right angle at the origin |
| `sqLen_add` | `|u + v|^2 = |u|^2 + |v|^2 + 2(u . v)` |
| `pythagoras` | `|u + v|^2 = |u|^2 + |v|^2` when `u . v = 0` |

## What Lean is, for a reader who has never used it

Lean is a programming language and an interactive proof assistant. You write a
mathematical statement as a type, and you write a proof as a program whose type
is that statement. Lean checks the program.

- **Types and propositions.** In Lean a proposition is a type, and a proof of it
  is a term of that type. The statement `sqLen (x1 + x2) (y1 + y2) = sqLen x1 y1
  + sqLen x2 y2` is a type. A term of that type is a proof.
- **Terms and definitions.** `def` introduces a definition, here `dot` and
  `sqLen`. Definitions are transparent unless marked otherwise, so the checker
  can unfold them during a proof.
- **Theorems.** `theorem` names a statement and its proof. Once proved, the name
  can be used elsewhere, as `sqLen_add` is used inside `pythagoras`.
- **Tactics.** A proof written `by ...` is a script of tactics. A tactic inspects
  the current goal and produces proof steps. `rw [sqLen_add]` rewrites with a
  known equation. `simp` simplifies with a list of lemmas. `omega` decides
  linear arithmetic over integers. `decide` evaluates a decidable claim.
- **The kernel.** Every tactic ultimately produces a proof term, and a small
  trusted kernel checks that term against the statement. Tactics can be wrong or
  fail, but they cannot smuggle in an unproved claim: the kernel rejects it. This
  is why a Lean proof is trustworthy in a way that a numerical check is not.
- **Mathlib.** Mathlib is a large community library of mathematics built on Lean,
  with real numbers, analysis, algebra and much more. This project does not need
  it, which keeps the build small and offline. Mathlib does provide tactics such
  as `ring` and `nlinarith` that would shorten Step 1.

## Scope, stated honestly

This file proves the theorem for integer coordinate vectors. That is a real
restriction: it does not quantify over all real coordinates. The identity in
Step 1 is valid in any commutative ring, and the same expansion gives the
real-valued statement once square roots and an ordered field are available. That
general version needs a library such as Mathlib and is not part of this
repository.

The proof is also not a restatement of an existing theorem. `sqLen_add` is proved
from the definitions by distribution and arithmetic, and `pythagoras` uses it.

## Where Lean is used beyond this exercise

- Research mathematics: large formalization projects check proofs that are too
  long or too subtle for a single reader, and proof assistants are used to verify
  new results in combinatorics, analysis and algebra.
- Software and hardware: verified compilers, operating system components,
  processors and cryptographic implementations, where a bug is expensive.
- Cryptography and blockchains: formal proofs of protocol invariants and of
  arithmetic used in signature schemes.
- AI for mathematics: theorem provers are a test bed for automated reasoning,
  because a proposed proof can be checked mechanically instead of trusted.
- Teaching: a student can state a theorem and get an immediate, precise answer
  about whether a proof is complete, including which step is missing.

## Repository layout

    Pythagoras.lean   the definitions, the two theorems and the 3-4-5 check
    Axioms.lean       prints the axioms the two theorems depend on
    lakefile.lean     the Lake package definition, no dependencies
    lean-toolchain    pins Lean to v4.15.0
    README.md         this document
    BUILD.log         versions, file hash and the output of the three checks

## Reproducing the check

    lake build

or, without Lake:

    lean Pythagoras.lean

Both commands must exit with status 0 and print no errors.

To confirm that no `sorry` slipped in:

    lake env lean Axioms.lean

The two printed lines name `propext` and `Quot.sound` only.
