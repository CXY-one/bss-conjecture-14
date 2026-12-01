import BSSChart
import Mathlib.Data.Finset.Sort

/-! On the rectangle we reverse the row coordinate and keep the column coordinate.
Antichains in this product order encode precisely the PBW diagonals of minors. -/
namespace BSS.Chart
open scoped BigOperators

variable {d c : ℕ}

/-- Pairwise incomparability for the product order on the dual of rows and columns
in their usual order. The implication also permits the two arguments to coincide. -/
def GridAntichain (S : Finset (Cell d c)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, y.1 ≤ x.1 → x.2 ≤ y.2 → x = y

noncomputable def diagonalCells (I : Minor d c) : Finset (Cell d c) :=
  Finset.univ.image (fun i : Fin I.1.val => (I.2.1 i, I.2.2 i))

noncomputable def cellIndicator (S : Finset (Cell d c)) : Cell d c →₀ ℕ :=
  ∑ x ∈ S, Finsupp.single x 1

theorem diagonalExp_indicator (I : Minor d c) : diagonalExp I = cellIndicator (diagonalCells I) := by
  classical
  unfold cellIndicator diagonalCells diagonalExp
  rw [Finset.sum_image]
  intro i _ j _ h
  exact I.2.1.injective (congrArg Prod.fst h)

theorem diagonal_is_antichain (I : Minor d c) : GridAntichain (diagonalCells I) := by
  intro x hx y hy hr hc
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  have h : i = j := le_antisymm (I.2.2.le_iff_le.mp hc) (I.2.1.le_iff_le.mp hr)
  rw [h]

/-- Order occupied rows increasingly. Each selects a unique occupied cell, and
incomparability forces the selected columns to increase in lockstep. -/
theorem antichain_is_diagonal {S : Finset (Cell d c)} (hS : GridAntichain S) :
    ∃ I : Minor d c, diagonalCells I = S := by
  classical
  let rows := S.image Prod.fst
  let row : Fin rows.card ↪o Fin d := rows.orderEmbOfFin rfl
  have occupied (i : Fin rows.card) : ∃ j : Fin c, (row i, j) ∈ S := by
    obtain ⟨⟨r, s⟩, h, hr⟩ := Finset.mem_image.mp (rows.orderEmbOfFin_mem rfl i)
    change r = row i at hr
    exact ⟨s, hr ▸ h⟩
  choose col hcol using occupied
  have hstrict : StrictMono col := by
    intro i j hij
    apply lt_of_not_ge
    intro hc
    have he := hS _ (hcol j) _ (hcol i) (row.strictMono hij).le hc
    exact (row.strictMono hij).ne (congrArg Prod.fst he.symm)
  have hcard : rows.card ≤ d := by simpa using Finset.card_le_univ rows
  let I : Minor d c := ⟨⟨rows.card, Nat.lt_succ_of_le hcard⟩, row, OrderEmbedding.ofStrictMono col hstrict⟩
  refine ⟨I, ?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact hcol i
  · intro hx
    have hr : x.1 ∈ rows := Finset.mem_image_of_mem _ hx
    obtain ⟨i, hi : row i = x.1⟩ := (show x.1 ∈ Set.range row by
      simpa [row, Finset.range_orderEmbOfFin] using hr)
    have he : (row i, col i) = x := by
      rcases le_total (col i) x.2 with h | h
      · exact hS _ (hcol i) _ hx hi.ge h
      · exact (hS _ hx _ (hcol i) hi.le h).symm
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩

/-- Exact set equality in the integer exponent lattice. -/
theorem diagonal_range_eq_antichain_indicators :
    Set.range (diagonalExp : Minor d c → _) = cellIndicator '' {S : Finset (Cell d c) | GridAntichain S} := by
  ext u
  constructor
  · rintro ⟨I, rfl⟩
    exact ⟨_, diagonal_is_antichain I, (diagonalExp_indicator I).symm⟩
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨I, rfl⟩ := antichain_is_diagonal hS
    exact ⟨I, diagonalExp_indicator I⟩

#print axioms diagonalExp_indicator
#print axioms diagonal_is_antichain
#print axioms antichain_is_diagonal
#print axioms diagonal_range_eq_antichain_indicators
end BSS.Chart

namespace BSS.Chart
open scoped BigOperators

/-- The exponent set in every bidegree, with the p-layer summands represented
as antichain indicators and the q-layer summands as points of the unit simplex. -/
theorem exponents_eq_mixed_antichain_sums (d c a b : ℕ) :
    (exponents d c a b : Set (Cell d c →₀ ℕ)) =
      {v | ∃ (S : Fin a → Finset (Cell d c)) (q : Fin b → Option (Cell d c)),
        (∀ i, GridAntichain (S i)) ∧ v = (∑ i, cellIndicator (S i)) + ∑ j, entryExp (q j)} := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨w, rfl⟩ := (Set.Finite.mem_toFinset _).mp hv
    refine ⟨fun i => diagonalCells (w.1 i), w.2, fun i => diagonal_is_antichain _, ?_⟩
    simp only [wordExp, diagonalExp_indicator]
  · rintro ⟨S, q, hS, rfl⟩
    choose I hI using fun i => antichain_is_diagonal (hS i)
    apply (Set.Finite.mem_toFinset _).mpr
    refine ⟨(I, q), ?_⟩
    simp only [wordExp, diagonalExp_indicator, hI]

#print axioms exponents_eq_mixed_antichain_sums
end BSS.Chart
