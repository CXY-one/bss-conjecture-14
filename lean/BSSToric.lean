import BSSChart
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic

/-! A fiber criterion for radicality of a toric initial ideal, for an arbitrary
additive map of exponent monoids and an arbitrary monomial order. -/
namespace BSS.Toric
open MvPolynomial
open scoped MonomialOrder
abbrev Exp (σ : Type*) := σ →₀ ℕ
variable {σ τ K : Type*} [Field K]
variable (A : Exp σ →+ Exp τ) (o : MonomialOrder σ)

noncomputable def param (K : Type*) [Field K] : MvPolynomial σ K →ₐ[K] MvPolynomial τ K :=
  AddMonoidAlgebra.mapDomainAlgHom K K A

/-- The smallest exponent in its fiber. -/
def Standard (u : Exp σ) : Prop := ∀ v, A v = A u → u ≼[o] v

theorem existsUnique_standard (u : Exp σ) : ∃! v, A v = A u ∧ Standard A o v := by
  let S := {x : o.syn | A (o.toSyn.symm x) = A u}
  have hS : S.Nonempty := ⟨o.toSyn u, by simp [S]⟩
  obtain ⟨x, hx, hmin⟩ := wellFounded_lt.has_min S hS
  let v := o.toSyn.symm x
  have hv : Standard A o v := by
    intro w hw
    have hwS : o.toSyn w ∈ S := by simpa [S] using hw.trans hx
    simpa [v] using (le_of_not_gt (hmin _ hwS))
  refine ⟨v, ⟨hx, hv⟩, ?_⟩
  intro w hw
  exact o.toSyn.injective (le_antisymm (hw.2 _ (hx.trans hw.1.symm)) (hv _ (hw.1.trans hx.symm)))

theorem param_monomial (u : Exp σ) (a : K) :
    param A K (monomial u a) = monomial (A u) a := Finsupp.mapDomain_single

/-- Precisely the nonminimal members of the integer fibers occur as leading
exponents of nonzero polynomials in the kernel of monomial substitution. -/
theorem nonstandard_iff_kernel_lead (u : Exp σ) :
    ¬ Standard A o u ↔ ∃ p : MvPolynomial σ K,
      p ∈ RingHom.ker (param A K).toRingHom ∧ p ≠ 0 ∧ o.degree p = u := by
  classical
  constructor
  · intro h
    simp only [Standard, not_forall, exists_prop, not_le] at h
    obtain ⟨v, hv, hlt⟩ := h
    let U := monomial u (1 : K)
    let V := monomial v (1 : K)
    have hu : o.degree U = u := by simp [U, o.degree_monomial]
    have hv' : o.degree V = v := by simp [V, o.degree_monomial]
    have hcompare : o.degree V ≺[o] o.degree U := by simpa only [hu, hv'] using hlt
    refine ⟨U - V, ?_, ?_, (o.degree_sub_of_lt hcompare).trans hu⟩
    · change param A K (U - V) = 0
      simp [U, V, param_monomial, hv]
    · exact sub_ne_zero.mpr (fun e => hcompare.ne (congrArg (fun p => o.toSyn (o.degree p)) e.symm))
  · rintro ⟨p, hp, hp0, rfl⟩ hmin
    let e := o.degree p
    have he : e ∈ p.support := mem_support_iff.mpr ((MonomialOrder.coeff_degree_ne_zero_iff (m := o)).mpr hp0)
    have hker : Finsupp.mapDomain A p = 0 := hp
    have eqzero := DFunLike.congr_fun hker (A e)
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single e] at eqzero
    · rw [Finsupp.single_eq_same] at eqzero
      exact (Finsupp.mem_support_iff.mp he) eqzero
    · intro v hv hvne
      apply Finsupp.single_eq_of_ne
      intro hav
      exact hvne (o.toSyn.injective (le_antisymm (o.le_degree hv) (hmin _ hav)))
    · exact fun h => False.elim (h he)

/-- Span of the initial monomials of the toric kernel. Over a field its nonzero
leading coefficients are units, so the normalized monomials generate the ideal. -/
noncomputable def initialIdeal (K : Type*) [Field K] : Ideal (MvPolynomial σ K) :=
  Ideal.span ((fun u => monomial u (1 : K)) ''
    {u | ∃ p : MvPolynomial σ K, p ∈ RingHom.ker (param A K).toRingHom ∧ p ≠ 0 ∧ o.degree p = u})

theorem nonstandard_upward {u v : Exp σ} (hu : ¬Standard A o u) (huv : u ≤ v) :
    ¬Standard A o v := by
  obtain ⟨w, rfl⟩ := le_iff_exists_add.mp huv
  simp only [Standard, not_forall, exists_prop, not_le] at hu ⊢
  obtain ⟨z, hz, hlt⟩ := hu
  exact ⟨z + w, by simp [hz], by simpa only [map_add, add_lt_add_iff_right] using hlt⟩

theorem mem_initial_iff (p : MvPolynomial σ K) :
    p ∈ initialIdeal A o K ↔ ∀ e ∈ p.support, ¬ Standard A o e := by
  change p ∈ Ideal.span _ ↔ _
  rw [mem_ideal_span_monomial_image]
  constructor
  · intro h e he
    obtain ⟨j, hj, hje⟩ := h e he
    exact nonstandard_upward A o ((nonstandard_iff_kernel_lead (K := K) A o j).mpr hj) hje
  · exact fun h e he => ⟨e, (nonstandard_iff_kernel_lead (K := K) A o e).mp (h e he), le_rfl⟩

theorem monomial_mem_initial_iff (u : Exp σ) :
    monomial u (1 : K) ∈ initialIdeal A o K ↔ ¬ Standard A o u := by
  classical
  simp [mem_initial_iff, support_monomial]

/-- Squarefree initial ideal criterion formulated using the actual ideal radical.
Filtering to standard terms makes the converse valid for arbitrary polynomials. -/
theorem radical_iff_standard_multiples : (initialIdeal A o K).IsRadical ↔
    ∀ u : Exp σ, Standard A o u → ∀ n : ℕ, 0 < n → Standard A o (n • u) := by
  classical
  let J := initialIdeal A o K
  constructor
  · intro h u hu n _
    apply Classical.byContradiction
    intro hn
    have hp : (monomial u (1 : K)) ^ n ∈ J := by
      simpa only [monomial_pow, one_pow] using (monomial_mem_initial_iff (K := K) A o _).mpr hn
    exact ((monomial_mem_initial_iff A o u).mp (h ⟨n, hp⟩)) hu
  · intro h
    rw [Ideal.isRadical_iff_pow_one_lt 2 (by decide)]
    intro f hf
    let r : MvPolynomial σ K := Finsupp.filter (Standard A o) f
    have hdiff : f - r ∈ J := by
      apply (mem_initial_iff A o _).mpr
      intro e he hstd
      apply (mem_support_iff.mp he)
      change coeff e f - (Finsupp.filter (Standard A o) f) e = 0
      simp [Finsupp.filter_apply, hstd, coeff]
    have hfr : (Ideal.Quotient.mk J) f = (Ideal.Quotient.mk J) r := Ideal.Quotient.eq.mpr hdiff
    have hr2 : r ^ 2 ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_pow, ← hfr, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
    suffices hr : r = 0 by simpa [hr] using hdiff
    apply Classical.byContradiction
    intro hr
    let e := o.degree r
    have he : e ∈ r.support := mem_support_iff.mpr ((MonomialOrder.coeff_degree_ne_zero_iff (m := o)).mpr hr)
    have hstd : Standard A o e := (Finset.mem_filter.mp he).2
    have hcoeff : coeff (2 • e) (r ^ 2) ≠ 0 := by
      rw [show 2 • e = 2 • o.degree r from rfl, o.coeff_pow_nsmul_degree]
      exact pow_ne_zero _ ((MonomialOrder.leadingCoeff_ne_zero_iff (m := o)).mpr hr)
    exact ((mem_initial_iff A o _).mp hr2 _ (mem_support_iff.mpr hcoeff)) (h e hstd 2 (by decide))

#print axioms existsUnique_standard
#print axioms param_monomial
#print axioms nonstandard_iff_kernel_lead
#print axioms nonstandard_upward
#print axioms mem_initial_iff
#print axioms monomial_mem_initial_iff
#print axioms radical_iff_standard_multiples
end BSS.Toric

namespace BSS.Chart
open MvPolynomial
open BSS.Toric

abbrev Label (d c : ℕ) := Minor d c ⊕ Option (Cell d c)
abbrev Parameter (d c : ℕ) := Bool ⊕ Cell d c

/-- `false` and `true` record the two homogeneous coordinates on the p and q layers. -/
noncomputable def columnExp {d c : ℕ} : Label d c → Exp (Parameter d c)
  | .inl I => Finsupp.single (.inl false) 1 + Finsupp.mapDomain Sum.inr (diagonalExp I)
  | .inr j => Finsupp.single (.inl true) 1 + Finsupp.mapDomain Sum.inr (entryExp j)

noncomputable def configuration (d c : ℕ) : Exp (Label d c) →+ Exp (Parameter d c) :=
  (Finsupp.linearCombination ℕ columnExp).toAddMonoidHom

theorem chart_toric_variable {d c : ℕ} (K : Type*) [Field K] (label : Label d c) :
    param (configuration d c) K (X label) = monomial (columnExp label) 1 := by
  change param _ K (monomial (Finsupp.single label 1) 1) = _
  rw [param_monomial]
  simp [configuration, Finsupp.linearCombination_single]

/-- The criterion for the exponent configuration consisting of every minor diagonal
in the p layer and the simplex of individual entries and the unit in the q layer. -/
theorem chart_toric_radical_iff {d c : ℕ} (K : Type*) [Field K] (o : MonomialOrder (Label d c)) :
    (initialIdeal (configuration d c) o K).IsRadical ↔
    ∀ u : Exp (Label d c), Standard (configuration d c) o u →
      ∀ n : ℕ, 0 < n → Standard (configuration d c) o (n • u) :=
  radical_iff_standard_multiples _ _

#print axioms chart_toric_variable
#print axioms chart_toric_radical_iff
end BSS.Chart

namespace BSS.Toric
open scoped MonomialOrder

/-- A smaller representative of the fiber over a multiple gives a negative
certificate as soon as the original representative is known to be standard. -/
theorem nonradical_of_fiber_witness {σ τ : Type*} (K : Type*) [Field K]
    (A : Exp σ →+ Exp τ) (o : MonomialOrder σ) {u v : Exp σ} {n : ℕ}
    (hu : Standard A o u) (hn : 0 < n) (hfiber : A v = A (n • u)) (hlt : v ≺[o] n • u) :
    ¬ (initialIdeal A o K).IsRadical := by
  intro hr
  exact (not_lt_of_ge (((radical_iff_standard_multiples A o).mp hr u hu n hn) v hfiber)) hlt

/-- Checking only doubling already suffices. Iterate doubling and use downward
closure of standard monomials to recover every positive multiple. -/
theorem radical_iff_standard_double {σ τ : Type*} (K : Type*) [Field K]
    (A : Exp σ →+ Exp τ) (o : MonomialOrder σ) :
    (initialIdeal A o K).IsRadical ↔ ∀ u, Standard A o u → Standard A o (2 • u) := by
  rw [radical_iff_standard_multiples]
  refine ⟨fun h u hu => h u hu 2 (by decide), ?_⟩
  intro h u hu n _
  have hp (k : ℕ) : Standard A o (2^k • u) := by
    induction k with
    | zero => simpa using hu
    | succ k ih => simpa [pow_succ, mul_comm, mul_smul] using h _ ih
  have hle : n • u ≤ 2^n • u := by
    exact nsmul_le_nsmul_left (by positivity) (Nat.lt_two_pow_self.le)
  apply Classical.byContradiction
  exact fun hn => nonstandard_upward A o hn hle (hp n)

#print axioms nonradical_of_fiber_witness
#print axioms radical_iff_standard_double
end BSS.Toric
