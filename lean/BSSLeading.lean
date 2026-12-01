import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Distinct leading exponents in one finite-dimensional polynomial subspace. -/
namespace BSS
open MvPolynomial
open scoped BigOperators MonomialOrder

variable {σ K : Type*} [Field K] (m : MonomialOrder σ)

/-- Extracting the coefficient at the largest active exponent proves independence. -/
theorem independent_of_distinct_leads {ι : Type*} (f : ι → MvPolynomial σ K)
    (hne : ∀ i, f i ≠ 0) (hinj : Function.Injective (fun i => m.degree (f i))) :
    LinearIndependent K f := by
  classical
  rw [linearIndependent_iff']
  intro s a hsum i hi
  by_contra hai
  let active := s.filter (fun j => a j ≠ 0)
  have hi' : i ∈ active := Finset.mem_filter.mpr ⟨hi, hai⟩
  obtain ⟨k, hk, hmax⟩ := active.exists_max_image (fun j => m.toSyn (m.degree (f j))) ⟨i, hi'⟩
  obtain ⟨hks, hak⟩ := Finset.mem_filter.mp hk
  let e := m.degree (f k)
  have zeroSum := congrArg (fun p : MvPolynomial σ K => coeff e p) hsum
  simp only [coeff_sum, coeff_smul, smul_eq_mul, coeff_zero] at zeroSum
  have single : ∑ j ∈ s, a j * coeff e (f j) = a k * coeff e (f k) := by
    apply Finset.sum_eq_single k
    · intro j hjs hjk
      by_cases haj : a j = 0
      · simp [haj]
      have hja : j ∈ active := Finset.mem_filter.mpr ⟨hjs, haj⟩
      have hlt : m.degree (f j) ≺[m] e :=
        lt_of_le_of_ne (hmax j hja) (fun h => hjk (hinj (m.toSyn.injective h)))
      rw [m.coeff_eq_zero_of_lt hlt, mul_zero]
    · intro h
      exact (h hks).elim
  rw [single] at zeroSum
  exact (mul_ne_zero hak ((MonomialOrder.coeff_degree_ne_zero_iff (m := m)).mpr (hne k))) zeroSum

/-- Each realized exponent costs at least one dimension. -/
theorem card_leads_le_finrank (V : Submodule K (MvPolynomial σ K))
    [Module.Finite K V] (E : Finset (σ →₀ ℕ))
    (realized : ∀ e ∈ E, ∃ p ∈ V, p ≠ 0 ∧ m.degree p = e) :
    E.card ≤ Module.finrank K V := by
  classical
  choose f hmem hne hexp using fun i : E => realized i.val i.property
  let v (i : E) : V := ⟨f i, hmem i⟩
  have hinj : Function.Injective (fun i : E => m.degree (f i)) := by
    intro i j hij
    apply Subtype.ext
    simpa only [hexp] using hij
  have hli : LinearIndependent K v :=
    (independent_of_distinct_leads m f hne hinj).of_comp V.subtype
  simpa using hli.fintype_card_le_finrank

/-- A finite set of realized exponents of cardinality equal to the Hilbert function
is exactly the set of all leading exponents in this homogeneous piece. -/
theorem leading_exponents_eq_of_card (V : Submodule K (MvPolynomial σ K))
    [Module.Finite K V] (E : Finset (σ →₀ ℕ))
    (realized : ∀ e ∈ E, ∃ p ∈ V, p ≠ 0 ∧ m.degree p = e)
    (hdim : Module.finrank K V = E.card) :
    {e | ∃ p ∈ V, p ≠ 0 ∧ m.degree p = e} = (E : Set (σ →₀ ℕ)) := by
  classical
  ext e
  refine ⟨?_, realized e⟩
  intro he
  by_contra h
  have hnew : e ∉ E := h
  have bound := card_leads_le_finrank m V (insert e E) (by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact he
    · exact realized a ha)
  rw [Finset.card_insert_of_not_mem hnew, hdim] at bound
  omega

#print axioms independent_of_distinct_leads
#print axioms card_leads_le_finrank
#print axioms leading_exponents_eq_of_card
end BSS
