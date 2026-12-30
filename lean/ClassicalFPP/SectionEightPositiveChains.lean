import ClassicalFPP.SectionEightChainShift
import ClassicalFPP.SectionEightExceptions

/-! Placement of the unitary blocks in the signed spectrum. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ClassicalFPP.SectionEight
open SectionSix UnitaryBlockDatum
variable {I : Type} [Fintype I] {S : Sites I} {p q : ℕ}
  {B : UnitaryBlockDatum p q} {s : ℝ} {d : ℕ} {t : ℤ}

def Belongs (b : UnitaryBlock) (x : ℝ) : Prop :=
  (∃ i, x = b.content + b.exponent i ∨ x = b.content - b.exponent i) ∨
    (b.topSize ≠ b.bottomSize ∧ x = b.content)

/-- A unitary chain in the folded compact rows. Its exponents are
placed at sites of the same content. Signs are immaterial on the
selected interval, where the roots have been contracted. -/
structure PositiveChain (S : Sites I) (d : ℕ) (v : I → ℝ) where
  p : ℕ
  q : ℕ
  B : UnitaryBlockDatum p q
  valid : B.IsValid
  fundamental : B.IsFundamental
  s : ℝ
  rows : Rows S B s
  placement : ∀ k x, Belongs (B.block k) x →
    ∃ i, S.content i = (B.block k).content - s ∧ |v i| = |x - s| ∧
      (0 < Longest.height S d i → v i = x - s)
  A : Type
  g : Type
  [ring : CommRing A]
  [hopf : HopfAlgebra ℝ A]
  [lie : LieRing g]
  [algebra : LieAlgebra ℂ g]
  pair : GKCoordinates (ℂ ⊗[ℝ] A) g
  [presentation : pair.Presentation]
  F : UnitarySignatureContext pair p q
  unitary : F.ChainSigns
  H : (F.representation B).InvariantHermitianForm F.conjugation
  normalized : F.Normalized B H

attribute [instance] PositiveChain.ring PositiveChain.hopf PositiveChain.lie PositiveChain.algebra
attribute [instance] PositiveChain.presentation

variable {v : I → ℝ} {ℓ h : ℝ}
namespace PositiveChain
variable (T : PositiveChain S d v) (L : Longest S d t)

/-- A prescribed occurrence of a coordinate on the signed chain. -/
def Contains (i : I) : Prop :=
  ∃ k, S.content i = (T.B.block k).content - T.s ∧ Belongs (T.B.block k) (v i + T.s)

/-- The possible obstructions to transfer by exterior Pieri. -/
def Obstructed (L : Longest S d t) : Prop :=
  ∀ ε i j, T.F.DirectionalWitness T.B T.H ε i j →
    T.rows.blocked d (if ε = .plus then false else true) (lowerIndex T.B ε i j) ∨
      T.rows.lowered ε i j ∈ Set.range L.index

theorem retained_low (low : ∀ i, |v (L.index i)| ≤ ℓ)
    {ε : UnitaryDirection} {i : Fin T.p} {j : Fin T.q}
    (hr : T.rows.lowered ε i j ∈ Set.range L.index) :
    Low T.B T.s ℓ (lowerIndex T.B ε i j) := by
  let k := lowerIndex T.B ε i j
  have he : S.content (T.rows.lowered ε i j) = (T.B.block k).content - T.s := by
    cases ε
    · exact T.rows.bottom_content j
    exact T.rows.top_content i
  obtain ⟨a,ha⟩ := hr
  rw [← ha] at he
  have du : 0 < d := Nat.zero_lt_of_lt a.isLt
  have hc : (T.B.block k).content - T.s = 1/2 := by
    rw [← he]
    apply L.content_half
    intro hz
    rw [(S.content_zero_iff _).mpr hz] at he
    linarith [T.rows.positive T.valid k]
  have bound (x) (hx : Belongs (T.B.block k) x) : x ≤ T.s + ℓ := by
    obtain ⟨b,hb,hv,_⟩ := T.placement k x hx
    have hb' : b ∈ Set.range L.index := by
      by_contra hn
      linarith [L.outside_content du hn]
    obtain ⟨l,rfl⟩ := hb'
    have hb₀ := low l
    rw [hv] at hb₀
    linarith [(abs_le.mp hb₀).2]
  refine ⟨?_,fun u ↦ bound _ (.inl ⟨u,.inl rfl⟩)⟩
  by_cases hu : (T.B.block k).topSize ≠ (T.B.block k).bottomSize
  · exact bound _ (.inr ⟨hu,rfl⟩)
  let u : Fin (min (T.B.block k).topSize (T.B.block k).bottomSize) :=
    ⟨0,by have := (T.valid.1 k).1; omega⟩
  exact (le_add_of_nonneg_right ((T.valid.1 k).2.2.2 u)).trans
    (bound _ (.inl ⟨u,.inl rfl⟩))

theorem ordinary (obs : T.Obstructed L)
    (gap : AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h)
    (low : ∀ i, |v (L.index i)| ≤ ℓ)
    (i : I) (hi : 0 < Longest.height S d i) (hit : T.Contains i) :
    (h ≤ Longest.height S d i → h ≤ v i) ∧ (Longest.height S d i < h → |v i| ≤ ℓ) := by
  have h₀ : i ∉ Set.range L.index := fun h ↦ hi.ne (abs_eq_zero.mpr ((L.contracted_iff i).mpr h)).symm
  rw [Longest.height,L.contracted_outside h₀,S.abs_signed]
  obtain ⟨k,hk,hx⟩ := hit
  have spec : v i + T.s ∈ T.B.spectrum := ⟨k,hx⟩
  have avoid (x) (hx : x ∈ T.B.spectrum) : |x - T.s| ≤ ℓ ∨ h ≤ |x - T.s| := by
    obtain ⟨b,hb⟩ := hx
    obtain ⟨a,_,ha,_⟩ := T.placement b x hb
    rw [← ha]
    exact gap.separates _ (Set.mem_range_self a)
  rcases ordinary_with_exceptions (W := T.rows.boundary L T.valid)
      T.unitary T.valid T.fundamental T.normalized
      (fun ε i j hw ↦ (obs ε i j hw).imp_right (T.retained_low L low))
      gap.nonneg gap.width (T.rows.positive T.valid) avoid with ⟨lo,hl⟩|⟨up,hu⟩
  · exact ⟨fun ht ↦ by linarith [lo k,gap.width],
      fun _ ↦ by simpa only [add_sub_cancel_right] using hl _ spec⟩
  exact ⟨fun _ ↦ by simpa only [add_sub_cancel_right] using hu _ spec,
    fun ht ↦ by linarith [up k]⟩

/-- A positive chain has no junction obstruction if every coordinate
survives the contraction. The chain may contain repeated signed values. -/
theorem steps (obs : T.Obstructed L) (pos : ∀ i, 0 < Longest.height S d i)
    (i : I) (hit : T.Contains i) :
    ∃ (n : ℕ) (e : Fin (n + 1) ↪ I), i ∈ Set.range e ∧ (∃ j, 0 < v (e j)) ∧
      ∀ j : Fin n, |v (e j.succ) - v (e j.castSucc)| ≤ 1 := by
  have no (u : Fin d) : False :=
    (pos (L.index u)).ne (abs_eq_zero.mpr (L.contracted_inside u)).symm
  obtain ⟨k,_,hx⟩ := hit
  refine chain_steps T.unitary T.valid T.fundamental T.normalized ?_
    (T.rows.positive T.valid) ?_ i ⟨k,hx⟩
  · intro ε i j hw
    rcases obs ε i j hw with h|⟨u,_⟩
    · exact no ⟨0,by rw [h.1]; decide⟩
    exact no u
  rintro x ⟨b,hb⟩
  obtain ⟨a,_,_,he⟩ := T.placement b x hb
  exact ⟨a,he (pos a)⟩

end PositiveChain
end ClassicalFPP.SectionEight
