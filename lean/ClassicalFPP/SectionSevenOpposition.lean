import ClassicalFPP.SectionSevenTwists
import ClassicalFPP.SectionSevenRank
import ClassicalFPP.SectionSevenMinimal
import ClassicalFPP.SectionSixCompactAction
import ClassicalFPP.SectionThreeSelection

/-! The odd split chamber. The tempered parameter is labeled by its
isomorphism class on the fixed Levi. Uniqueness of the Langlands
datum is used only at the origin. -/

noncomputable section
open Representation Module CategoryTheory Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {c : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}

/-- Same chamber and same vanishing roots of type D. -/
def SameFace (x y : Fin c → ℝ) : Prop :=
  (∀ i j, y i ≤ y j ↔ x i ≤ x j) ∧
  ∀ i j, i ≠ j → (y i + y j = 0 ↔ x i + x j = 0)

/-- The action of opposition composed with the Cartan involution
after putting the axis a last in the dominant ordering. -/
def opposition (a : Fin c) (x : Fin c → ℝ) (i : Fin c) : ℝ :=
  if i = a then -x i else x i

theorem LineMotion.opposition_fixed (M : LineMotion 0 x I) (hc : c % 2 = 1) :
    ∃ a : Fin c, ∀ t : Ray, SameFace x (move I x t.val) ∧
      (∀ i, move I x t.val a ≤ move I x t.val i) ∧
      opposition a (move I x t.val) = move I x t.val := by
  obtain ⟨a, ha⟩ := M.split_zero rfl hc
  refine ⟨a, fun t ↦ ⟨⟨(M.same_face t.property).1, (M.same_face t.property).2.1⟩,
    fun i ↦ ?_, ?_⟩⟩
  · rw [ha, move]
    exact add_nonneg (M.nonneg i) (by split; exact t.property; exact le_rfl)
  funext i
  by_cases h : i = a
  · subst i
    simp only [opposition, ↓reduceIte, ha, neg_zero]
  simp [opposition, h]

open LieAlgebra
variable {A g K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [Group K] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {S J : Ray → Representations.{0} P.pairCoordinates} {δ : CompactType A}

/-- The compact decomposition at a tempered face, its central-twist
identifications, and the Langlands correspondence on the face. The
labels also include the images under opposition, which need not
belong to the original list of inducing summands. -/
structure SplitData (x : Fin c → ℝ) (I : Finset (Fin c))
    (P : CartanPair A g) [P.pairCoordinates.Presentation] (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (S J : Ray → Representations.{0} P.pairCoordinates) (δ : CompactType A) where
  compat : CartanEquivariant P
  ι : Type
  [finite : Fintype ι]
  [dec : DecidableEq ι]
  V : Ray → ι → Type
  [add : ∀ t i, AddCommGroup (V t i)]
  [space : ∀ t i, Module ℂ (V t i)]
  summand : ∀ t i, Representation ℂ K (V t i)
  decomposition : (compactAt κ (S origin)).Equiv
    (Representation.directSum (summand origin))
  transport : ∀ (t : Ray), SameFace x (move I x t.val) → ∀ i,
    (summand t i).Equiv (summand origin i)
  Label : Type
  label : ι → Label
  change : Fin c → Label → Label
  quotient : Ray → Label → Representations.{0} P.pairCoordinates
  selected : ∀ t i, Occurs (typeAt κ δ) (summand t i) → Nonempty (J t ≅ quotient t (label i))
  uniqueness : ∀ u v, Nonempty (quotient origin u ≅ quotient origin v) → u = v
  natural : ∀ (t : Ray) (a : Fin c), SameFace x (move I x t.val) →
    (∀ i, move I x t.val a ≤ move I x t.val i) →
    opposition a (move I x t.val) = move I x t.val → ∀ u,
      Nonempty (twisted compat (quotient t u) ≅ quotient t (change a u))

attribute [instance] SplitData.finite SplitData.dec SplitData.add SplitData.space

namespace SplitData

variable (T : SplitData x I P κ S J δ)
    (M : LineMotion 0 x I) (hc : c % 2 = 1)
    (hm : finrank ℂ ((typeAt κ δ).IntertwiningMap (compactAt κ (S origin))) = 1)

include M hm in
theorem fixed :
    ∃! i, ∀ t, Occurs (typeAt κ δ) (T.summand t i) := by
  let μ := typeAt κ δ
  have hd : finrank ℂ (μ.IntertwiningMap (Representation.directSum (T.summand origin))) = 1 :=
    (multiplicityPostEquiv μ T.decomposition).finrank_eq.symm.trans hm
  let : FiniteDimensional ℂ (μ.IntertwiningMap (Representation.directSum (T.summand origin))) :=
    .of_finrank_pos (by rw [hd]; exact zero_lt_one)
  let : FiniteDimensional ℂ (∀ i, μ.IntertwiningMap (T.summand origin i)) :=
    Module.Finite.equiv (finiteSumMultiplicityEquiv μ (T.summand origin))
  let : ∀ i, FiniteDimensional ℂ (μ.IntertwiningMap (T.summand origin i)) := fun i ↦
    Module.Finite.of_surjective
      (LinearMap.proj i : (∀ j, μ.IntertwiningMap (T.summand origin j)) →ₗ[ℂ]
        μ.IntertwiningMap (T.summand origin i))
      (Function.surjective_eval (β := fun j ↦ μ.IntertwiningMap (T.summand origin j)) i)
  exact SectionThree.selected_tempered_index_fixed μ T.summand origin hd
    (fun t i ↦ multiplicityPostEquiv μ
      (T.transport t ⟨(M.same_face t.property).1, (M.same_face t.property).2.1⟩ i))

include T M hc hm in
theorem twist (h₀ : TwistInvariant (J origin) (complexificationLieEquiv P.theta)) :
    ∀ t, TwistInvariant (J t) (complexificationLieEquiv P.theta) := by
  obtain ⟨i, hi, _⟩ := T.fixed M hm
  obtain ⟨a, ha⟩ := M.opposition_fixed hc
  have he (t : Ray) : Nonempty (twisted T.compat (T.quotient t (T.label i)) ≅
      T.quotient t (T.change a (T.label i))) :=
    T.natural t a (ha t).1 (ha t).2.1 (ha t).2.2 _
  have hl : T.change a (T.label i) = T.label i := by
    obtain ⟨E⟩ := he origin
    obtain ⟨U⟩ := T.selected origin i (hi origin)
    obtain ⟨F⟩ := (twist_iso T.compat _).mp h₀
    exact T.uniqueness _ _ ⟨E.symm ≪≫ (twistedIso T.compat U).symm ≪≫ F ≪≫ U⟩
  intro t
  obtain ⟨U⟩ := T.selected t i (hi t)
  have ht := he t
  rw [hl] at ht
  obtain ⟨E⟩ := ht
  exact (twist_iso T.compat _).mpr ⟨twistedIso T.compat U ≪≫ E ≪≫ U.symm⟩

end SplitData
end ClassicalFPP.SectionSeven
