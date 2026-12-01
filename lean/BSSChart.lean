import BSSLeading
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Rename

/-! Bihomogeneous components of the minor parametrization after stripping the common
factor `t^a s^b`. The parameter order is restricted by the BSS diagonal condition. -/
namespace BSS.Chart
open MvPolynomial
open scoped BigOperators

abbrev Cell (d c : ℕ) := Fin d × Fin c
/-- All square submatrices, with both index lists strictly increasing. The empty
submatrix is included by the value `k = 0`. -/
abbrev Minor (d c : ℕ) := Σ k : Fin (d + 1), (Fin k.val ↪o Fin d) × (Fin k.val ↪o Fin c)

private instance finiteEmbedding (k d : ℕ) : Finite (Fin k ↪o Fin d) :=
  Finite.of_injective (fun f : Fin k ↪o Fin d => (f : Fin k → Fin d)) DFunLike.coe_injective

variable {K : Type*} [Field K] {d c : ℕ}

noncomputable def minorPoly (I : Minor d c) : MvPolynomial (Cell d c) K :=
  Matrix.det (Matrix.of (fun i j => X (I.2.1 i, I.2.2 j)))

/-- The diagonal of a minor selects one variable in each chosen row and column. -/
noncomputable def diagonalExp (I : Minor d c) : Cell d c →₀ ℕ :=
  ∑ i : Fin I.1.val, Finsupp.single (I.2.1 i, I.2.2 i) 1

theorem minor_ne_zero (I : Minor d c) : minorPoly (K := K) I ≠ 0 := by
  let ρ (a : Fin I.1.val × Fin I.1.val) : Cell d c := (I.2.1 a.1, I.2.2 a.2)
  have hρ : Function.Injective ρ := by
    intro u v h
    exact Prod.ext (I.2.1.injective (congrArg Prod.fst h)) (I.2.2.injective (congrArg Prod.snd h))
  have hdet : minorPoly (K := K) I = rename ρ (Matrix.det (Matrix.mvPolynomialX _ _ K)) := by
    rw [AlgHom.map_det]
    apply congrArg Matrix.det
    ext i j : 1
    simp [Matrix.mvPolynomialX, Matrix.map_apply, ρ]
  rw [hdet, ← map_zero (rename ρ : _ →ₐ[K] _)]
  exact fun h => Matrix.det_mvPolynomialX_ne_zero (Fin I.1.val) K ((rename_injective ρ hρ) h)

noncomputable def entryPoly : Option (Cell d c) → MvPolynomial (Cell d c) K
  | none => 1
  | some u => X u

noncomputable def entryExp : Option (Cell d c) → (Cell d c →₀ ℕ)
  | none => 0
  | some u => Finsupp.single u 1

theorem entry_ne_zero (u : Option (Cell d c)) : entryPoly (K := K) u ≠ 0 := by
  cases u <;> simp [entryPoly, X_ne_zero]

theorem entry_degree (o : MonomialOrder (Cell d c)) (u : Option (Cell d c)) :
    o.degree (entryPoly (K := K) u) = entryExp u := by
  cases u <;> simp [entryPoly, entryExp, MonomialOrder.degree_X]

abbrev Word (d c a b : ℕ) := (Fin a → Minor d c) × (Fin b → Option (Cell d c))
variable {a b : ℕ}

noncomputable def wordPoly (w : Word d c a b) : MvPolynomial (Cell d c) K :=
  (∏ i, minorPoly (w.1 i)) * ∏ j, entryPoly (w.2 j)

noncomputable def wordExp (w : Word d c a b) : Cell d c →₀ ℕ :=
  (∑ i, diagonalExp (w.1 i)) + ∑ j, entryExp (w.2 j)

noncomputable def piece (K : Type*) [Field K] (d c a b : ℕ) :=
  Submodule.span K (Set.range (wordPoly (K := K) : Word d c a b → _))

noncomputable def exponents (d c a b : ℕ) : Finset (Cell d c →₀ ℕ) :=
  (Set.finite_range (wordExp : Word d c a b → _)).toFinset

theorem word_ne_zero (w : Word d c a b) : wordPoly (K := K) w ≠ 0 := by
  apply mul_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => minor_ne_zero _
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => entry_ne_zero _

theorem word_degree (o : MonomialOrder (Cell d c))
    (diagonal : ∀ I : Minor d c, o.degree (minorPoly (K := K) I) = diagonalExp I)
    (w : Word d c a b) : o.degree (wordPoly (K := K) w) = wordExp w := by
  have hp : (∏ i, minorPoly (K := K) (w.1 i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => minor_ne_zero _
  have hq : (∏ j, entryPoly (K := K) (w.2 j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => entry_ne_zero _
  simp only [wordPoly, wordExp, o.degree_mul hp hq,
    o.degree_prod (fun i _ => minor_ne_zero (K := K) (w.1 i)),
    o.degree_prod (fun j _ => entry_ne_zero (K := K) (w.2 j)), diagonal, entry_degree]

/-- For the actual minor/entry chart, a Hilbert dimension count implies the
leading exponents of the entire piece are precisely the sums of diagonals. -/
theorem chart_piece_leads (o : MonomialOrder (Cell d c))
    (diagonal : ∀ I : Minor d c, o.degree (minorPoly (K := K) I) = diagonalExp I)
    (hilbert : Module.finrank K (piece K d c a b) = (exponents d c a b).card) :
    {e | ∃ p ∈ piece K d c a b, p ≠ 0 ∧ o.degree p = e} = (exponents d c a b : Set _) := by
  letI : Module.Finite K (piece K d c a b) := Module.Finite.span_of_finite K (Set.finite_range _)
  apply leading_exponents_eq_of_card o _ _ _ hilbert
  intro e he
  obtain ⟨w, rfl⟩ := (Set.Finite.mem_toFinset _).mp he
  exact ⟨wordPoly w, Submodule.subset_span (Set.mem_range_self _), word_ne_zero w, word_degree o diagonal w⟩

#print axioms minor_ne_zero
#print axioms entry_ne_zero
#print axioms entry_degree
#print axioms word_ne_zero
#print axioms word_degree
#print axioms chart_piece_leads
end BSS.Chart
