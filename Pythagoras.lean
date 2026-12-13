/-
  The Pythagorean theorem for integer coordinate vectors.

  A right triangle is placed at the origin with its two legs given by the
  vectors u = (x1, y1) and v = (x2, y2). The legs are perpendicular exactly
  when the dot product u.v is zero. The third side is u + v, and this file
  proves that |u + v|^2 = |u|^2 + |v|^2 under that hypothesis.

  The development uses only the Lean 4 core library. No Mathlib, no `sorry`,
  no new axioms.
-/

namespace Pythagoras

/-- The dot product of two integer vectors in the plane. -/
def dot (x1 y1 x2 y2 : Int) : Int :=
  x1 * x2 + y1 * y2

/-- The squared length of an integer vector in the plane. -/
def sqLen (x y : Int) : Int :=
  x * x + y * y

/--
The squared length of a sum is the sum of the squared lengths plus twice the
dot product. This is the algebraic core of the theorem; it holds for every
pair of integer vectors, not only perpendicular ones.
-/
theorem sqLen_add (x1 y1 x2 y2 : Int) :
    sqLen (x1 + x2) (y1 + y2) =
      sqLen x1 y1 + sqLen x2 y2 + 2 * dot x1 y1 x2 y2 := by
  have h2 : 2 * dot x1 y1 x2 y2 = dot x1 y1 x2 y2 + dot x1 y1 x2 y2 := by
    omega
  rw [h2]
  simp only [sqLen, dot, Int.mul_add, Int.add_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc, Int.add_assoc, Int.add_comm,
    Int.add_left_comm]

/--
The Pythagorean theorem. If the two legs are perpendicular, the square of the
hypotenuse equals the sum of the squares of the legs.
-/
theorem pythagoras (x1 y1 x2 y2 : Int) (h : dot x1 y1 x2 y2 = 0) :
    sqLen (x1 + x2) (y1 + y2) = sqLen x1 y1 + sqLen x2 y2 := by
  rw [sqLen_add]
  omega

/-- The 3-4-5 triangle: legs (3, 0) and (0, 4) give a hypotenuse squared of 25. -/
example : sqLen (3 + 0) (0 + 4) = sqLen 3 0 + sqLen 0 4 := by
  decide

end Pythagoras
