import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

namespace BSS.FourColumns
variable {ι R : Type*} [CommRing R]

noncomputable def tripleMinor (M : Matrix (Fin 3) ι R) (a b c : ι) : R :=
  Matrix.det (M.submatrix id ![a,b,c])

/-- A repeated first row in a four-column determinant gives the mixed relation,
including both homogeneous scalar factors. -/
theorem mixed_minor_relation (M : Matrix (Fin 3) ι R) (a b c d : ι) (s t : R) :
    (s * M 0 c) * (t * tripleMinor M a b d) - (t * tripleMinor M a c d) * (s * M 0 b) +
    (t * tripleMinor M b c d) * (s * M 0 a) - (s * M 0 d) * (t * tripleMinor M a b c) = 0 := by
  simp [tripleMinor, Matrix.det_fin_three, Matrix.submatrix_apply]
  ring

/-- In a diagonal of order three, if the second column is `b`, the first must lie
strictly below `b`. The given row-one multiset forces it to be `a`. -/
theorem row_one_assignment {ι : Type*} [LinearOrder ι] {a b c x y : ι}
    (hbc : b < c) (hxb : x < b)
    (he : ({x, y} : Multiset ι) = {a, c}) : x = a ∧ y = c := by
  classical
  have hx : x ∈ ({a, c} : Multiset ι) := he ▸ (by simp : x ∈ ({x, y} : Multiset ι))
  rcases (show x = a ∨ x = c by simpa using hx) with rfl | rfl
  · exact ⟨rfl, by simpa using he⟩
  · exact (lt_asymm hbc hxb).elim

#print axioms mixed_minor_relation
#print axioms row_one_assignment
end BSS.FourColumns
