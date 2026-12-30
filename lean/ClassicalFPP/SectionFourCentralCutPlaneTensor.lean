import Batteries.Tactic.OpenPrivate
import AlgebraicFPP.Symplectic.InverseCoordinateCoaction
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralCutFineHalfDensity
import ClassicalFPP.SectionFourCentralFineLeviPlaneBound
import ClassicalFPP.SectionFourLemma44Planes
import ClassicalFPP.SectionFourParabolicProductCartanProjection
import ClassicalFPP.SectionFourParabolicPositiveFactorProjection
import ClassicalFPP.SectionFourZeroFactorRho
import ClassicalFPP.SectionFourContentStagesSelectedCompatibility
import ClassicalFPP.SectionFourCentralCutRelative
import ClassicalFPP.SectionFourCentralCutSelectedLowest
import ClassicalFPP.ZuckermanProduct
import ClassicalFPP.RationalCoinductionProductComparison
import ClassicalFPP.SpectralPartEigenbasis
import ClassicalFPP.ProductPairAdmissibility
import ClassicalFPP.CompactChamberHalfSum
import ClassicalFPP.SectionFourOrderedLeviTypes

/-! The intermediate Levi tensor and its lowest compact type. -/

noncomputable section
open Langlands.HarishChandra

set_option quotPrecheck false
set_option cleanup.letToHave false

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.RationalCoinduction
open scoped TensorProduct ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

namespace ClassicalFPP.SectionFour

set_option allowUnsafeReducibility true in
attribute [local reducible] originalNativeCompactWeightData
attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)

local notation "c" => centralContentValue ∘ signedContent μ
local notation "r" => (contentLevelIndexSet c 0).card
local notation "η" => centralContentFactorWeight μ
local notation "hη" => centralContentFactorWeight_antitone μ hμ

variable {s j b : ℕ} (hs : 2 * s ≤ (contentLevelIndexSet (centralContentValue ∘ signedContent μ) 0).card) (hp : 0 < s) (hlen : 2 * s + j + b = (contentLevelIndexSet (centralContentValue ∘ signedContent μ) 0).card)
  (hηform : ∀ i, centralContentFactorWeight μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "h₀" => central_signedContent_ne_zero s hp (η) hlen hηform
local notation "Q" => originalContentParabolic r (η) (hη) (h₀)
local notation "centralGeometry" => centralOriginalCartanGeometry s hs hp (η) (hη) hlen hηform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "commonCompact" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs (η)
local notation "I" => centralOriginalInductionGeometry s hs hp (η) (hη) hlen hηform
local notation "centralWeights" => originalNativeCompactWeightData r
local notation "P" => originalSymplecticCartanPair r
local notation "Fib" => fun k : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = k}
local notation "PL" => centralOriginalOrdinaryLeviPair s hs hp (η) (hη) hlen hηform
local notation "C₀" => centralLinearLeviCoordinates s hs hp (η) (hη) hlen hηform

/-- Projection onto a direct factor of the Levi commutes with the
Cartan action and therefore preserves its positive root spaces. -/
theorem centralCut_positive_projection
    {A₀ B : Type} {g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
    {P₁ : CartanPair A₀ g₀} [P₁.pairCoordinates.Presentation] (D : ProperThetaStableParabolic P₁ B) [D.ambientPair.Presentation]
    {L S : Type} [LieRing L] [LieAlgebra ℂ L] [LieRing S] [LieAlgebra ℂ S]
    (e : (L × S) ≃ₗ⁅ℂ⁆ D.l) (x : D.leviPositiveRootSubalgebra) :
    e ((e.symm x.val).1, 0) ∈ D.leviPositiveRootSubalgebra := by
  let f := e.toLieHom.comp (LieHom.inl ℂ L S)
  let pr := (LieHom.fst ℂ L S).comp e.symm.toLieHom
  let j := LieSubalgebra.inclusion D.cartan_le_levi
  have he (H : D.C.h) (y : D.l) : (f.comp pr) ⁅j H, y⁆ = ⁅j H, (f.comp pr) y⁆ := by
    apply e.symm.injective
    change e.symm (e ((e.symm ⁅j H, y⁆).1, (0 : S))) =
      e.symm ⁅j H, e ((e.symm y).1, (0 : S))⁆
    rw [LieEquiv.symm_apply_apply, LieEquiv.map_lie, LieEquiv.map_lie, LieEquiv.symm_apply_apply]
    change (⁅(e.symm (j H)).1, (e.symm y).1⁆, (0 : S)) =
      (⁅(e.symm (j H)).1, (e.symm y).1⁆, ⁅(e.symm (j H)).2, (0 : S)⁆)
    rw [lie_zero]
  exact leviPositiveRootSubalgebra_preserved_by_cartan_map D (f.comp pr).toLinearMap he x

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized character on the central fine Levi is obtained by
restricting the ambient fine parameter. The injection intertwines the
action of the central fine Lie algebra on its original defining axes. -/
theorem centralCut_fineCharacter_of_inclusion
    (hf : signedContent μ ≠ 0)
    (Z : Representations.{0} (originalContentParabolic n μ hμ hf).leviPair)
    (fineParameter : Module.Dual ℂ (originalNativeFullCartan n))
    (hZ : (originalContentParabolic n μ hμ hf).HasLeviInfinitesimalCharacter Z fineParameter)
    (M : Representations.{0} (Q).leviPair) (T : M.V →ₗ[ℂ] Z.V) (hT : Function.Injective T)
    (hLie : ∀ (x : (Q).l) (v : M.V), T (M.action x v) =
      Z.action (centralContentFineLieEquiv μ hμ (x, 0)) (T v)) :
    (Q).HasLeviInfinitesimalCharacter M (zeroFactorFullParameter c fineParameter) := by
  let A := originalContentParabolic n μ hμ hf
  let S := originalGradedLevi (nonzeroContentIndexSet c).card
    (signedContent μ ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
  let E : ((Q).l × S) ≃ₗ⁅ℂ⁆ A.l := centralContentFineLieEquiv μ hμ
  have hNi (x : (Q).leviPositiveRootSubalgebra) : E (x.val, 0) ∈ A.leviPositiveRootSubalgebra := by
    change (centralContentFineLieEquiv μ hμ (x.val, 0)).val ∈ originalGradedRadical n (originalLowestPositiveVector μ)
    rw [centralContentFineLieEquiv_include]
    exact (centralContentFactor_positive_iff μ hμ x.val.val).2 x.property
  have hNr (x : A.leviPositiveRootSubalgebra) :
      (E.symm x.val).1 ∈ (Q).leviPositiveRootSubalgebra := by
    have hx := centralCut_positive_projection A E x
    change (centralContentFineLieEquiv μ hμ ((E.symm x.val).1, 0)).val ∈
      originalGradedRadical n (originalLowestPositiveVector μ) at hx
    rw [centralContentFineLieEquiv_include] at hx
    exact (centralContentFactor_positive_iff μ hμ (E.symm x.val).1.val).1 hx
  have hi := centralContentFineCartanInclusion_square μ hμ
  have hr := centralContentFineCartanRestriction_square μ hμ
  have hρ := positiveLeviFactor_rhoL (Q) A E (zeroFactorCartanInclusion c) hi hNi hNr
  exact leviCharacter_of_productFactor A (Q) E (zeroFactorCartanInclusion c)
    (zeroFactorCartanRestriction c) hi hr hNi hNr hρ Z fineParameter hZ M T hT hLie

section Selection

variable (hf : signedContent μ ≠ 0) (hc : centralContentValue ∘ signedContent μ ≠ 0)

local notation "Pamb" => originalSymplecticCartanPair n
local notation "Af" => originalContentParabolic n μ hμ hf
local notation "Cf" => originalContentBottomLayerCartan n μ hμ hf
local notation "Ac" => centralContentParabolic n μ hμ hc
local notation "Cc" => centralContentBottomLayerCartan n μ hμ hc
local notation "Damb" => originalNativeCompactWeightData n
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "Ncut" => contentTransformNestedData n μ hμ hf centralContentValue
  centralContentValue_monotone centralContentValue_odd hc

private theorem centralCut_tensor_injective {U V : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {u : V} (hu : u ≠ 0) : Function.Injective ((TensorProduct.mk ℂ U V).flip u) := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hu
  apply Function.LeftInverse.injective (g := fun v ↦ TensorProduct.rid ℂ U
    (TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) l v))
  intro x
  simp [hl]

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The identification of the selected fine module by induction in
stages preserves its central factor. If a relative inducing module for
the specified coarse constituent is realized as a direct product with
central factor `M`, the normalized fine character of `M` is the
restriction of the original selected fine parameter. -/
theorem centralCut_fineCharacter_of_relativeInducingTensor
    {X : HC.{0} (splitSymplecticPresentation n).pair}
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (hδ : (Damb).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hwt : (Damb).IsHighestWeight δ (ωμ))
    (Zf : ABPTV.CorrespondingLeviDatum (Cf) X (ωμ) (α))
    (Zc : ABPTV.CorrespondingLeviDatum (Cc) X (ωμ) (α))
    (W : Representations.{0} (Af).leviPair)
    (hW : InLeviAdmissiblePacket (Cf) (@Sub.sub (Module.Dual ℂ (originalNativeCompactCartan n)) inferInstance α ((Af).rhoU.comp (Cf).includeCompact)) W)
    (hSub : Representations.IsSubquotient Zc.inducing
      (((Ncut).relative.rightInductionFunctor (Ac).levi_preservesBracket
        (Ncut).relative.degree).obj W))
    (M : Representations.{0} (Q).leviPair)
    {U : Type} [AddCommGroup U] [Module ℂ U] (u : U) (hu : u ≠ 0)
    (T : M.V ⊗[ℂ] U ≃ₗ[ℂ] W.V)
    (hLie : ∀ (x : (Q).l) (v : M.V) (w : U), T (M.action x v ⊗ₜ[ℂ] w) =
      W.action (centralContentFineLieEquiv μ hμ (x, 0)) (T (v ⊗ₜ[ℂ] w))) :
    (Q).HasLeviInfinitesimalCharacter M (zeroFactorFullParameter c Zf.parameter) := by
  have hRelative : RelativePacketSubquotient (Ncut) (Cc)
      (@Sub.sub (Module.Dual ℂ (originalNativeCompactCartan n)) inferInstance α ((Ac).rhoU.comp (Cc).includeCompact)) W Zc.inducing :=
    ⟨hSub, Zc.lowestType, Zc.lowestWeight, Zc.lowest.1, Zc.lowest.2.1, Zc.levi_lambda⟩
  obtain ⟨e⟩ := selectedFine_iso_relative_inducing (Ncut) δ hX hδ hwt
    (originalContentBottomCartan_isLambdaA n μ hμ hf)
    (originalContentBottomCartan_contains n μ hμ hf)
    (contentTransformBottomCartan_contains n μ hμ centralContentValue
      centralContentValue_monotone centralContentValue_odd hc)
    Zf Zc W hW hRelative
  let J := (TensorProduct.mk ℂ M.V U).flip u
  have hJ : Function.Injective J := centralCut_tensor_injective (U := M.V) (V := U) hu
  let R := Representations.linearMap e.inv
  have hR : Function.Injective R := Representations.injective_of_mono e.inv
  let f := R.comp (T.toLinearMap.comp J)
  have hF : Function.Injective f := hR.comp (T.injective.comp hJ)
  apply centralCut_fineCharacter_of_inclusion μ hμ hp hlen hηform hf
    Zf.inducing Zf.parameter Zf.character M f hF
  intro x v
  change R (T (M.action x v ⊗ₜ[ℂ] u)) =
    Zf.inducing.action (centralContentFineLieEquiv μ hμ (x, 0)) (R (T (v ⊗ₜ[ℂ] u)))
  exact (congrArg R (hLie x v u)).trans
    ((Representations.morphism_intertwines e.inv).1 _ _)

end Selection

-- Compare the coactions before projecting to their underlying linear maps.
def centralCut_colinear {D X Z : Type}
    [CommRing D] [HopfAlgebra ℂ D] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Z] [Module ℂ Z] (a : TauCeti.Comodule ℂ D X)
    (b : TauCeti.Comodule ℂ D Z) (j : X →ₗ[ℂ] Z) : Prop :=
  j.rTensor D ∘ₗ a.coact = b.coact ∘ₗ j
set_option maxHeartbeats 750000 in
private theorem centralCut_product_colinear
    {A B D U V X Y : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (i : A →ₐc[ℂ] D) (j : B →ₐc[ℂ] D)
    (a : TauCeti.Comodule ℂ A U) (b : TauCeti.Comodule ℂ B V)
    (a' : TauCeti.Comodule ℂ A X) (b' : TauCeti.Comodule ℂ B Y)
    (f : U →ₗ[ℂ] X) (g : V →ₗ[ℂ] Y)
    (hf : f.rTensor A ∘ₗ a.coact = a'.coact ∘ₗ f)
    (hg : g.rTensor B ∘ₗ b.coact = b'.coact ∘ₗ g) :
    let d₁ := corestrictRationalComodule i.toCoalgHom a
    let d₂ := corestrictRationalComodule j.toCoalgHom b
    let d₁' := corestrictRationalComodule i.toCoalgHom a'
    let d₂' := corestrictRationalComodule j.toCoalgHom b'
    centralCut_colinear (RationalComodule.product d₁ d₂)
      (RationalComodule.product d₁' d₂') (f.prodMap g) := by
  intro d₁ d₂ d₁' d₂'
  let := a
  let := b
  let := a'
  let := b'
  let := d₁
  let := d₂
  let := d₁'
  let := d₂'
  let := RationalComodule.product d₁ d₂
  let := RationalComodule.product d₁' d₂'
  let F : TauCeti.Comodule.Hom ℂ A U X := ⟨f, hf⟩
  let G : TauCeti.Comodule.Hom ℂ B V Y := ⟨g, hg⟩
  let F' := TauCeti.Comodule.corestrictHom i.toCoalgHom F
  let G' := TauCeti.Comodule.corestrictHom j.toCoalgHom G
  exact (productLift d₁' d₂' (F'.comp (productFst d₁ d₂))
    (G'.comp (productSnd d₁ d₂))).map_coact

private theorem centralCut_adjoint_range {D g h : Type} [CommRing D] [HopfAlgebra ℂ D]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    (U : GKCoordinates D g) [U.Presentation] (V : GKCoordinates D h) [V.Presentation]
    (j : g →ₗ⁅ℂ⁆ h) (hj : Function.Injective j)
    (he : centralCut_colinear U.adjoint V.adjoint j.toLinearMap) :
    centralCut_colinear (RationalInduction.lieRangePair j hj U).adjoint
      V.adjoint j.range.incl.toLinearMap :=
  RationalInduction.lieRangePair_adjoint («P» := V) (P₀ := U) j hj he

set_option maxHeartbeats 1200000 in
private theorem centralCut_product_adjoint
    {A B g h g' h' : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    [LieRing g'] [LieAlgebra ℂ g'] [LieRing h'] [LieAlgebra ℂ h']
    (U : GKCoordinates (ℂ ⊗[ℝ] A) g) [U.Presentation] (V : GKCoordinates (ℂ ⊗[ℝ] B) h) [V.Presentation]
    (U₁ : GKCoordinates (ℂ ⊗[ℝ] A) g') [U₁.Presentation] (V₁ : GKCoordinates (ℂ ⊗[ℝ] B) h') [V₁.Presentation]
    (f : g' →ₗ⁅ℂ⁆ g) (j : h' →ₗ⁅ℂ⁆ h)
    (hf : f.toLinearMap.rTensor _ ∘ₗ U₁.adjoint.coact = U.adjoint.coact ∘ₗ f.toLinearMap)
    (hj : j.toLinearMap.rTensor _ ∘ₗ V₁.adjoint.coact = V.adjoint.coact ∘ₗ j.toLinearMap) :
    centralCut_colinear (D := ℂ ⊗[ℝ] (A ⊗[ℝ] B)) (productPairCoordinates U₁ V₁).adjoint
      (productPairCoordinates U V).adjoint (f.prodMap j).toLinearMap := by
  have h := centralCut_product_colinear (A := ℂ ⊗[ℝ] A) (B := ℂ ⊗[ℝ] B)
    (D := ℂ ⊗[ℝ] (A ⊗[ℝ] B)) (productCoordinateInl A B) (productCoordinateInr A B)
    U₁.adjoint V₁.adjoint U.adjoint V.adjoint f.toLinearMap j.toLinearMap hf hj
  exact h

set_option maxHeartbeats 1200000 in
theorem centralCut_productParabolic_adjoint
    {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    (p : LieSubalgebra ℂ g) (q : LieSubalgebra ℂ h)
    (U : GKCoordinates (ℂ ⊗[ℝ] A) g) [U.Presentation] (V : GKCoordinates (ℂ ⊗[ℝ] B) h) [V.Presentation]
    (U₁ : GKCoordinates (ℂ ⊗[ℝ] A) p) [U₁.Presentation] (V₁ : GKCoordinates (ℂ ⊗[ℝ] B) q) [V₁.Presentation]
    (hsep : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
    (hp : p.incl.toLinearMap.rTensor _ ∘ₗ U₁.adjoint.coact = U.adjoint.coact ∘ₗ p.incl.toLinearMap)
    (hq : q.incl.toLinearMap.rTensor _ ∘ₗ V₁.adjoint.coact = V.adjoint.coact ∘ₗ q.incl.toLinearMap) :
    let s := (p.incl.prodMap q.incl).range
    let H := productParabolicPair p q U₁ V₁
    centralCut_colinear (D := ℂ ⊗[ℝ] (A ⊗[ℝ] B)) H.adjoint
      (productPairCoordinates U V).adjoint s.incl.toLinearMap := by
  intro s H
  have hj : Function.Injective (p.incl.prodMap q.incl) := by
    intro x y hxy
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hxy)) (Subtype.ext (congrArg Prod.snd hxy))
  have he := centralCut_product_adjoint U V U₁ V₁ p.incl q.incl hp hq
  have ha := centralCut_adjoint_range (D := ℂ ⊗[ℝ] (A ⊗[ℝ] B))
    (productPairCoordinates U₁ V₁) (productPairCoordinates U V) (p.incl.prodMap q.incl) hj he
  exact ha

section IntermediateSelection

variable (hcentral : signedContent (centralContentFactorWeight μ) ≠ 0) (hf : signedContent μ ≠ 0) (hc : centralContentValue ∘ signedContent μ ≠ 0)
local notation "Qᵢ" => originalContentParabolic r η hη hcentral

local notation "Pa" => originalSymplecticCartanPair n
local notation "Da" => originalNativeCompactWeightData n
local notation "Af" => originalContentParabolic n μ hμ hf
local notation "Cf" => originalContentBottomLayerCartan n μ hμ hf
local notation "Ac" => centralContentParabolic n μ hμ hc
local notation "Cc" => centralContentBottomLayerCartan n μ hμ hc
local notation "intermediateValue" => centralContentIntermediateValue
local notation "hm" => centralContentIntermediate_ne_zero μ hc
local notation "Am" => contentTransformParabolic n μ hμ intermediateValue
  centralContentIntermediateValue_monotone centralContentIntermediateValue_odd hm
local notation "Cm" => contentTransformBottomLayerCartan n μ hμ intermediateValue
  centralContentIntermediateValue_monotone centralContentIntermediateValue_odd hm
local notation "Nmc" => centralContentIntermediateNestedData μ hμ hc
local notation "E" => centralContentIntermediateLieEquiv μ hμ
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))

variable {X : HC.{0} (splitSymplecticPresentation n).pair}
variable (Zc : ABPTV.CorrespondingLeviDatum (centralContentBottomLayerCartan n μ hμ hc) X
  (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
  (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))))
variable (L : CentralContentSelectedFactors μ hμ hc Zc)

local notation "axes" => zeroContentProductAxes c
local notation "cz" => c ∘ (axes).symm ∘ Sum.inr
local notation "Y" => zeroGradeObject cz (zeroContentProductAxes_zero_grading c) L.W L.W_harishChandra
local notation "k" => (nonzeroContentIndexSet c).card
local notation "Pₑ" => originalGradedLeviPair k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
local notation "intermediateProductEquiv" => centralContentIntermediate_productEquivalence μ hμ

private def centralCut_regradeAxis {d : ℕ} {u v : Fin d → ℝ} (h : u = v)
    (x : originalGradedLevi d v) : originalGradedLevi d u :=
  ⟨x.val, by rw [h]; exact x.property⟩

private def centralCut_regradeProductCoordinates {l t : ℕ} (d : Fin n → ℝ)
    {u u' : Fin l → ℝ} {v v' : Fin t → ℝ} (hu : u = u') (hv : v = v')
    (ψ : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d) ≃ₐc[ℂ] (ℂ ⊗[ℝ]
      (compactLeviCoordinateAlgebra l u ⊗[ℝ] compactLeviCoordinateAlgebra t v))) :
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d) ≃ₐc[ℂ] (ℂ ⊗[ℝ]
      (compactLeviCoordinateAlgebra l u' ⊗[ℝ] compactLeviCoordinateAlgebra t v')) := by
  subst u'
  subst v'
  exact ψ

-- An inverse transport leaves the vectors unchanged. Pulling the point
-- back by the forward equivalence recovers the original compact action.
set_option maxHeartbeats 750000 in
private theorem centralCut_inverse_pair_atPoint {A B C g h : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C]
    [LieRing h] [LieAlgebra ℂ h]
    [LieRing g] [LieAlgebra ℂ g] (P₁ : GKCoordinates A g) [P₁.Presentation]
    (P₂ : GKCoordinates B h) [P₂.Presentation] (φ : A ≃ₐc[ℂ] B)
    (hB : AlgebraicPointsSeparate B) (β : h ≃ₗ⁅ℂ⁆ g)
    (hi : ∀ t, β (P₂.inclusion t) = P₁.inclusion (coordinateTangentMap φ.toBialgHom t))
    (ha : ∀ (p : B →ₐ[ℂ] ℂ) (x : h),
      β (atPoint p P₂.adjoint x) = atPoint (p.comp φ.toAlgEquiv.toAlgHom) P₁.adjoint (β x))
    (U : Representations.{0} P₂) (i : C →ₐc[ℂ] B) (p : B →ₐ[ℂ] ℂ) :
    let W := (pairCoordinateEquivalenceOfIso P₁ P₂ hB φ β hi ha).inverse.obj U
    (p.comp φ.toBialgHom.toAlgHom).comp (φ.symm.toBialgHom.comp i).toAlgHom =
      p.comp i.toAlgHom ∧
    atPoint (V := U.V) (p.comp φ.toBialgHom.toAlgHom) W.coaction = atPoint p U.coaction := by
  intro W
  have hW : W.coaction = corestrictRationalComodule φ.symm.toBialgHom.toCoalgHom U.coaction := by
    exact pairCoordinateEquivalenceOfIso_inverse_coaction P₁ P₂ hB φ β hi ha U
  rw [hW]
  have hp : (p.comp φ.toBialgHom.toAlgHom).comp φ.symm.toBialgHom.toAlgHom = p :=
    AlgHom.ext fun z ↦ congrArg p (φ.apply_symm_apply z)
  refine ⟨AlgHom.ext fun z ↦ DFunLike.congr_fun hp (i z), LinearMap.ext ?_⟩
  intro z
  exact (pairCoordinate_corestrict_atPoint (B := B) (C := A) φ.symm.toBialgHom
    U.coaction (p.comp φ.toBialgHom.toAlgHom) z).trans
      (congrArg (fun q : B →ₐ[ℂ] ℂ ↦ atPoint q U.coaction z) hp)

section InverseGrading

variable {l t : ℕ} (d : Fin n → ℝ) (a : Fin n ≃ Fin l ⊕ Fin t)
local notation "dL₁" => d ∘ a.symm ∘ Sum.inl
local notation "dR₁" => d ∘ a.symm ∘ Sum.inr
local notation "AL" => compactLeviCoordinateAlgebra l dL₁
local notation "AR" => compactLeviCoordinateAlgebra t dR₁
local notation "AB" => ℂ ⊗[ℝ] (AL ⊗[ℝ] AR)
local notation "PP" => productPairCoordinates
  (originalGradedLeviPair l dL₁) (originalGradedLeviPair t dR₁)

-- Compare the coaction on an arbitrary product module before inserting
-- a particular tensor product of modules.
open private product_algebraicPointsSeparate from ClassicalFPP.SectionFourContentLeviProductModule
set_option maxHeartbeats 12900000 in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
private abbrev centralCut_inverse_graded_atPoint
    (hsep : ∀ i j, d (a.symm (.inl i)) ≠ d (a.symm (.inr j)))
    (habs : ∀ i j, |d (a.symm (.inl i))| ≠ |d (a.symm (.inr j))|)
    (U : Representations.{0} PP) (i : (ℂ ⊗[ℝ] AL) →ₐc[ℂ] AB) (p : AB →ₐ[ℂ] ℂ) :=
  centralCut_inverse_pair_atPoint (A := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d)
    (B := AB) (C := ℂ ⊗[ℝ] AL) (originalGradedLeviPair n d) (PP)
    (compactLeviProductComplexHopfEquiv d a hsep) (product_algebraicPointsSeparate d a hsep)
    (contentLeviProductLieEquiv d a habs)
    (originalGradedLevi_product_inclusion d a hsep)
    (by
      intro pt elm
      exact originalGradedLevi_product_adjoint_atPoint d a hsep (WithConv.toConv pt) elm) U i p

end InverseGrading

set_option maxHeartbeats 2080000 in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- Transport of the two actions along equalities of the factor gradings. -/
private theorem centralCut_regradedTensor {l t : ℕ} (d : Fin n → ℝ) (a : Fin n ≃ Fin l ⊕ Fin t)
    (hsep : ∀ i j, d (a.symm (.inl i)) ≠ d (a.symm (.inr j)))
    (habs : ∀ i j, |d (a.symm (.inl i))| ≠ |d (a.symm (.inr j))|)
    (d₁ : Fin l → ℝ) (d₂ : Fin t → ℝ)
    (h₁ : d ∘ a.symm ∘ Sum.inl = d₁) (h₂ : d ∘ a.symm ∘ Sum.inr = d₂)
    (M : Representations.{0} (originalGradedLeviPair l d₁)) (N : Representations.{0} (originalGradedLeviPair t d₂))
    (h : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra l d₁ ⊗[ℝ]
      compactLeviCoordinateAlgebra t d₂))) :
    let H := (originalGradedLeviProductAdmissibleEquivalenceOn d a hsep habs d₁ d₂ h₁ h₂).val
    let W := H.inverse.obj (productPairTensor (originalGradedLeviPair l d₁)
      (originalGradedLeviPair t d₂) h M N)
    let Φ := compactLeviProductComplexHopfEquiv d a hsep
    let φ : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d) ≃ₐc[ℂ] (ℂ ⊗[ℝ]
      (compactLeviCoordinateAlgebra l d₁ ⊗[ℝ] compactLeviCoordinateAlgebra t d₂)) := by
      exact centralCut_regradeProductCoordinates d h₁ h₂ Φ
    let ι : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra l d₁) →ₐc[ℂ] (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d) :=
      h₁ ▸ originalCompactProductLeftCoordinate n d a Φ
    ∃ T : M.V ⊗[ℂ] N.V ≃ₗ[ℂ] W.V,
      (∀ x y v w, T (M.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] N.action y w) =
        W.action (contentLeviProductLieEquiv d a habs
          (centralCut_regradeAxis h₁ x, centralCut_regradeAxis h₂ y)) (T (v ⊗ₜ[ℂ] w))) ∧
      ∀ p : (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra l d₁ ⊗[ℝ] compactLeviCoordinateAlgebra t d₂)) →ₐ[ℂ] ℂ,
        (p.comp φ.toBialgHom.toAlgHom).comp ι.toAlgHom = p.comp (productCoordinateInl _ _).toAlgHom ∧
        ∀ v w, atPoint (p.comp φ.toBialgHom.toAlgHom) W.coaction (T (v ⊗ₜ[ℂ] w)) =
          T (atPoint (p.comp (productCoordinateInl _ _).toAlgHom) M.coaction v ⊗ₜ[ℂ]
             atPoint (p.comp (productCoordinateInr _ _).toAlgHom) N.coaction w) := by
  subst d₁
  subst d₂
  intro H W Φ φ ι
  let dL := d ∘ a.symm ∘ Sum.inl
  let dR := d ∘ a.symm ∘ Sum.inr
  let U := productPairTensor (originalGradedLeviPair l dL) (originalGradedLeviPair t dR) h M N
  let e := contentLeviProductLieEquiv d a habs
  refine ⟨LinearEquiv.refl ℂ (M.V ⊗[ℂ] N.V), ?_, ?_⟩
  · intro x y v w
    change U.action (x,y) (v ⊗ₜ[ℂ] w) = U.action (e.symm (e (x,y))) (v ⊗ₜ[ℂ] w)
    exact congrArg (fun z ↦ U.action z (v ⊗ₜ[ℂ] w)) (e.symm_apply_apply (x,y)).symm
  · intro p
    let A₁ := compactLeviCoordinateAlgebra l dL
    let A₂ := compactLeviCoordinateAlgebra t dR
    let P₁ := originalGradedLeviPair l dL
    let P₂ := originalGradedLeviPair t dR
    have hp := centralCut_inverse_graded_atPoint d a hsep habs
      U (productCoordinateInl A₁ A₂) p
    exact ⟨hp.1, fun v w ↦ (LinearMap.congr_fun hp.2 (v ⊗ₜ[ℂ] w)).trans
      (productPairTensor_atPoint (A := A₁) (B := A₂) P₁ P₂ h M N p v w)⟩

/-- The intermediate inducing representation is the intrinsic central
fine module tensored with the unchanged exterior representation. -/
def centralCut_intermediateTensor
    (M : Representations.{0} (Qᵢ).leviPair) (Vₑ : Representations.{0} Pₑ) : Representations.{0} (Am).leviPair :=
  (intermediateProductEquiv).inverse.obj (productPairTensor (Qᵢ).leviPair Pₑ
    (centralCut_fineProduct_separate μ) M Vₑ)

private theorem centralCut_join_val {l t : ℕ} (d d' : Fin n → ℝ) (a : Fin n ≃ Fin l ⊕ Fin t)
    (x : originalGradedLevi l (d ∘ a.symm ∘ Sum.inl))
    (y : originalGradedLevi t (d ∘ a.symm ∘ Sum.inr))
    (x' : originalGradedLevi l (d' ∘ a.symm ∘ Sum.inl))
    (y' : originalGradedLevi t (d' ∘ a.symm ∘ Sum.inr))
    (hx : x.val = x'.val) (hy : y.val = y'.val) :
    (contentLeviProductLieJoin d a (x,y)).val =
      (contentLeviProductLieJoin d' a (x',y')).val := by
  apply (symplecticComplexification («I» := Fin n)).injective
  apply Subtype.ext
  change contentLeviMatrix (contentLeviProductLieJoin d a (x,y)) =
    contentLeviMatrix (contentLeviProductLieJoin d' a (x',y'))
  rw [contentLeviProductLieJoin_matrix, contentLeviProductLieJoin_matrix]
  simp only [contentLeviMatrix, hx, hy]

private theorem centralCut_productEquiv_val {l t : ℕ} (d d' : Fin n → ℝ)
    (a : Fin n ≃ Fin l ⊕ Fin t)
    (hd : ∀ i j, |d (a.symm (.inl i))| ≠ |d (a.symm (.inr j))|)
    (hd' : ∀ i j, |d' (a.symm (.inl i))| ≠ |d' (a.symm (.inr j))|)
    (u : originalGradedLevi l (d ∘ a.symm ∘ Sum.inl) ×
      originalGradedLevi t (d ∘ a.symm ∘ Sum.inr))
    (v : originalGradedLevi l (d' ∘ a.symm ∘ Sum.inl) ×
      originalGradedLevi t (d' ∘ a.symm ∘ Sum.inr))
    (h₁ : u.1.val = v.1.val) (h₂ : u.2.val = v.2.val) :
    (contentLeviProductLieEquiv d a hd u).val =
      (contentLeviProductLieEquiv d' a hd' v).val := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  exact centralCut_join_val d d' a x y x' y' h₁ h₂

private def centralCut_axisLieEquiv {l : ℕ} {u v : Fin l → ℝ} (h : u = v) :
    originalGradedLevi l v ≃ₗ⁅ℂ⁆ originalGradedLevi l u :=
  LieEquiv.ofEq _ _ (congrArg (fun z : Fin l → ℝ ↦
    (originalGradedLevi l z : Set (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin l) ℝ))) h.symm)

private def centralCut_productLieEquiv {L M T U : Type*}
    [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
    [LieRing T] [LieAlgebra ℂ T] [LieRing U] [LieAlgebra ℂ U]
    (a : L ≃ₗ⁅ℂ⁆ M) (b : T ≃ₗ⁅ℂ⁆ U) : (L × T) ≃ₗ⁅ℂ⁆ (M × U) where
  __ := a.toLinearEquiv.prodCongr b.toLinearEquiv
  map_lie' {x y} := Prod.ext (a.map_lie x.1 y.1) (b.map_lie x.2 y.2)

private theorem centralCut_productLieEquiv_apply_pair {L M T U : Type*}
    [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
    [LieRing T] [LieAlgebra ℂ T] [LieRing U] [LieAlgebra ℂ U]
    (a : L ≃ₗ⁅ℂ⁆ M) (b : T ≃ₗ⁅ℂ⁆ U) (x : L) (y : T) :
    centralCut_productLieEquiv a b (x, y) = (a x, b y) := rfl

private theorem centralCut_first_apply {L M T : Type*}
    [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M] [LieRing T] [LieAlgebra ℂ T]
    (a : L ≃ₗ⁅ℂ⁆ M) (x : L) (y : T) :
    firstProductLieEquiv (T := T) a (x, y) = (a x, y) := rfl

private theorem centralCut_axisLieEquiv_val {l : ℕ} {u v : Fin l → ℝ}
    (h : u = v) (x : originalGradedLevi l v) :
    (centralCut_axisLieEquiv h x).val = x.val :=
  by subst u; rfl

set_option maxHeartbeats 750000 in
private theorem centralCut_intermediateAxisVal_graded
    (x : originalGradedLevi r (signedContent η))
    (y : originalGradedLevi k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)) :
    (zeroFactorProductLieEquiv c (x.val, y)).val = (E (x,y)).val := by
  let a := zeroFirstProductAxes c
  let d := intermediateValue ∘ signedContent μ
  let ex := centralCut_axisLieEquiv (centralContentIntermediate_central μ hμ)
  let ey := centralCut_axisLieEquiv (centralContentIntermediate_exterior μ)
  let ez := zeroGradeLieEquiv _ (zeroFirstProductAxes_zero_grading c)
  change (((firstProductLieEquiv (T := originalGradedLevi k (c ∘ a.symm ∘ Sum.inr)) ez).trans
    (contentLeviProductLieEquiv c a (zeroFirstProductAxes_abs_disjoint c))) (x.val,y)).val =
    (((centralCut_productLieEquiv ex ey).trans
      (contentLeviProductLieEquiv d a (centralIntermediateGrade_disjoint μ))) (x,y)).val
  rw [LieEquiv.trans_apply, LieEquiv.trans_apply,
    centralCut_first_apply, centralCut_productLieEquiv_apply_pair]
  exact centralCut_productEquiv_val c d a (zeroFirstProductAxes_abs_disjoint c)
    (centralIntermediateGrade_disjoint μ) (ez x.val,y) (ex x,ey y)
    ((zeroGradeLieEquiv_val _ (zeroFirstProductAxes_zero_grading c) x.val).trans
      (centralCut_axisLieEquiv_val (centralContentIntermediate_central μ hμ) x).symm)
    (centralCut_axisLieEquiv_val (centralContentIntermediate_exterior μ) y).symm

theorem centralCut_intermediateAxisVal (x : (Qᵢ).l)
    (y : originalGradedLevi k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)) :
    (zeroFactorProductLieEquiv c (x.val, y)).val = (E (x,y)).val :=
  centralCut_intermediateAxisVal_graded μ hμ x y

/-- Interchanging the two blocks preserves the embedded Lie algebra element. -/
theorem centralCut_join_swap {l t : ℕ} (d : Fin n → ℝ) (a : Fin n ≃ Fin l ⊕ Fin t)
    (x : originalGradedLevi l (d ∘ a.symm ∘ Sum.inl))
    (y : originalGradedLevi t (d ∘ a.symm ∘ Sum.inr)) :
    contentLeviProductLieJoin d (a.trans (Equiv.sumComm _ _)) (y,x) =
      contentLeviProductLieJoin d a (x,y) :=
  contentLeviProductLieJoin_sumComm d a x y

set_option maxHeartbeats 400000 in
private theorem centralCut_shift_coordinates {l : ℕ} (v : Fin l → ℂ)
    (ξ χ : Module.Dual ℂ (originalNativeCompactCartan l)) (d : Fin l → ℝ)
    (hχ : ∀ i, originalNativeCompactWeightCoordinates l χ i =
      (symplecticRadicalWeightCoefficient d i : ℂ)) :
    originalNativeCompactWeight l v = ξ + χ ↔ ∀ i, v i =
      originalNativeCompactWeightCoordinates l ξ i + (symplecticRadicalWeightCoefficient d i : ℂ) := by
  let f := originalNativeCompactWeightCoordinates l
  have hv := originalNativeCompactWeight_coordinates l v
  have hs (i : Fin l) : f (ξ + χ) i =
      f ξ i + (symplecticRadicalWeightCoefficient d i : ℂ) :=
    congrArg (fun z : ℂ ↦ f ξ i + z) (hχ i)
  constructor
  · intro h i
    exact (congrFun hv i).symm.trans ((congrArg (fun ξ' ↦ f ξ' i) h).trans (hs i))
  · intro h
    exact originalNativeCompactWeightCoordinates_injective l
      (funext fun i ↦ (congrFun hv i).trans ((h i).trans (hs i).symm))

include hμ in
set_option maxHeartbeats 650000 in
private theorem centralCut_factorWeight_shift (i : Fin r) :
    (η i : ℂ) = (μ ((zeroFirstProductAxes c).symm (.inl i)) : ℂ) -
      (symplecticRadicalWeightCoefficient c ((zeroFirstProductAxes c).symm (.inl i)) : ℂ) := by
  have hzero : c ((zeroFirstProductAxes c).symm (.inl i)) = 0 :=
    congrFun (zeroFirstProductAxes_zero_grading c) i
  have hcoeff := centralContentValue_radical μ ((zeroFirstProductAxes c).symm (.inl i)) hzero
  let j := Fin.cast (centralContentValue_zero_card μ) i
  have haxis : contentLevelIndex c 0 i = centralIndex μ j := by
    simpa only [j, Fin.cast_cast, Fin.cast_eq_self] using centralContentValue_zero_axis μ hμ j
  rw [hcoeff, zeroFirstProductAxes_zero, haxis]
  change (↑(centralWeight μ j) : ℂ) = _
  exact Int.cast_sub _ _

set_option maxHeartbeats 700000 in
private theorem centralCut_intermediate_shift
    (ψ₁ : Module.Dual ℂ (originalNativeCompactCartan r))
    (ψ₂ : Module.Dual ℂ (originalNativeCompactCartan n))
    (h₁ : originalNativeCompactWeight r (fun i ↦ (η i : ℂ)) =
      ψ₁ + (show Module.Dual ℂ (originalNativeCompactCartan r) from
        (originalContentBottomLayerCartan r η hη hcentral).noncompactShift))
    (h₂ : ωμ = ψ₂ + (show Module.Dual ℂ (originalNativeCompactCartan n) from (Cc).noncompactShift)) :
    let a := zeroFirstProductAxes c
    let ξ₁ := originalNativeCompactWeightCoordinates r ψ₁
    let ξ₂ := originalNativeCompactWeightCoordinates n ψ₂ ∘ a.symm ∘ Sum.inr
    ωμ = originalNativeCompactWeight n (Sum.elim ξ₁ ξ₂ ∘ a) +
      (show Module.Dual ℂ (originalNativeCompactCartan n) from (Cm).noncompactShift) := by
  intro a ξ₁ ξ₂
  let C₁ := originalContentBottomLayerCartan r η hη hcentral
  have hl := (centralCut_shift_coordinates (fun i ↦ (η i : ℂ)) ψ₁ C₁.noncompactShift (signedContent η)
    (originalContent_noncompactShift_coordinates r η hη hcentral C₁)).mp h₁
  have hr := (centralCut_shift_coordinates (fun i ↦ (μ i : ℂ)) ψ₂ (Cc).noncompactShift c
    (contentTransform_noncompactShift_coordinates n μ hμ centralContentValue
      centralContentValue_monotone centralContentValue_odd hc Cc)).mp h₂
  refine (centralCut_shift_coordinates (fun i ↦ (μ i : ℂ))
    (originalNativeCompactWeight n (Sum.elim ξ₁ ξ₂ ∘ a)) (Cm).noncompactShift
    (intermediateValue ∘ signedContent μ) (contentTransform_noncompactShift_coordinates n μ hμ
      intermediateValue centralContentIntermediateValue_monotone centralContentIntermediateValue_odd hm Cm)).mpr ?_
  have hco := centralContentIntermediate_noncompactShift_coefficients μ hμ
  intro i
  obtain ⟨t, rfl⟩ := a.symm.surjective i
  rw [originalNativeCompactWeight_coordinates, Function.comp_apply, Equiv.apply_symm_apply]
  cases t with
  | inl i =>
    rw [Sum.elim_inl, hco.1 i, Int.cast_add]
    have h := (centralCut_factorWeight_shift μ hμ i).symm.trans (hl i)
    exact (sub_eq_iff_eq_add.mp h).trans
      (by rw [add_assoc, add_comm _ (symplecticRadicalWeightCoefficient c _ : ℂ)])
  | inr i =>
    rw [Sum.elim_inr, hco.2 i]
    exact hr _

/-- Lowest occurring weights in the matrix description of a graded compact Levi. -/
private def centralCut_matrixLowest {l : ℕ} (d : Fin l → ℝ)
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (u : RationalRepresentation (compactLeviCoordinateAlgebra l d) U) (ξ : Fin l → ℂ) : Prop :=
  (∃ τ : CompactType (compactLeviCoordinateAlgebra l d), τ.Occurs u ∧
    ∃ x, OriginalNativeMatrixHighestVector d τ.action ξ x) ∧
  ∀ (τ : CompactType (compactLeviCoordinateAlgebra l d)) (ζ : Fin l → ℂ),
    τ.Occurs u → (∃ x, OriginalNativeMatrixHighestVector d τ.action ζ x) →
    compactLeviShiftedNorm d ξ ≤ compactLeviShiftedNorm d ζ

private theorem centralCut_matrixLowest_regrade {l : ℕ} {d d' : Fin l → ℝ} (h : d = d')
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (u : RationalRepresentation (compactLeviCoordinateAlgebra l d') U) (ξ : Fin l → ℂ)
    (hu : centralCut_matrixLowest d' u ξ) :
    centralCut_matrixLowest d (regradeCompactAction h u) ξ := by
  subst d'
  exact hu

section OrderedMinimum

variable (d : Fin n → ℝ) (hd : d ≠ 0)
  (hadapt : ∀ β : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos β →
      0 ≤ (β.1 (originalNativeFullCartanParameter n d)).re)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalAdaptedGradingParabolic n μ hμ d hd hadapt))

local notation "cutLevi" => (originalAdaptedGradingParabolic n μ hμ d hd hadapt).leviPair
local notation "cutCoord" => originalNativeCompactWeightCoordinates n

set_option maxHeartbeats 700000 in
private theorem centralCut_matrixLowest_of_lowest (M : Representations.{0} cutLevi)
    (τ : LeviCompactType (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d)) (ξ : C.Weight)
    (hlow : C.IsLeviLowest M τ ξ) : centralCut_matrixLowest d M.coaction (cutCoord ξ) := by
  let τ₀ : CompactType (compactLeviCoordinateAlgebra n d) := ⟨τ.dim, τ.action, τ.simple⟩
  refine ⟨⟨τ₀, hlow.1, originalAdaptedCartan_native_matrix_of_highest n μ hμ d hd hadapt C
    τ ξ hlow.2.1⟩, ?_⟩
  rintro σ ζ ho ⟨x, hx⟩
  let θ : LeviCompactType (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d) :=
    ⟨σ.dim, σ.action, σ.simple⟩
  let ζ₀ := originalNativeCompactWeight n ζ
  have hh : C.IsLeviHighestWeight θ ζ₀ := by
    apply originalAdaptedCartan_highest_of_native_matrix n μ hμ d hd hadapt C θ ζ₀ x hx.1
    · rw [show cutCoord ζ₀ = ζ from originalNativeCompactWeight_coordinates n ζ]
      exact hx.2.1
    · exact hx.2.2
  have hmin := hlow.2.2 θ ζ₀ ho hh
  rw [originalAdaptedCartan_compactLeviShiftedNorm n μ hμ d hd hadapt C ξ,
    originalAdaptedCartan_compactLeviShiftedNorm n μ hμ d hd hadapt C ζ₀,
    show cutCoord ζ₀ = ζ from originalNativeCompactWeight_coordinates n ζ] at hmin
  exact hmin

variable {p q : ℕ} (a : Fin n ≃ Fin p ⊕ Fin q)
  (hl : StrictMono (fun i : Fin p ↦ a.symm (.inl i)))
  (hr : StrictMono (fun j : Fin q ↦ a.symm (.inr j)))
  (hsep : ∀ (i : Fin p) (j : Fin q), d (a.symm (.inl i)) ≠ d (a.symm (.inr j)))
local notation "cutLeft" => d ∘ a.symm ∘ Sum.inl
local notation "cutRight" => d ∘ a.symm ∘ Sum.inr

set_option maxHeartbeats 400000 in
private theorem centralCut_join_coordinates (ξ₁ : Fin p → ℂ) (ξ₂ : Fin q → ℂ) :
    let ξ := originalNativeCompactWeight n (Sum.elim ξ₁ ξ₂ ∘ a)
    (cutCoord ξ ∘ a.symm ∘ Sum.inl = ξ₁) ∧ (cutCoord ξ ∘ a.symm ∘ Sum.inr = ξ₂) := by
  intro ξ
  have h := originalNativeCompactWeight_coordinates n (Sum.elim ξ₁ ξ₂ ∘ a)
  exact ⟨funext fun i ↦ (congrFun h (a.symm (.inl i))).trans
      (congrArg (Sum.elim ξ₁ ξ₂) (a.apply_symm_apply (.inl i))),
    funext fun i ↦ (congrFun h (a.symm (.inr i))).trans
      (congrArg (Sum.elim ξ₁ ξ₂) (a.apply_symm_apply (.inr i)))⟩

include hl hr hsep in
set_option maxHeartbeats 500000 in
private theorem centralCut_orderedNorm (ξ : C.Weight) :
    (originalNativeCompactWeightData n).weightForm (ξ + (2 : ℕ) • C.leviRhoCompact)
      (ξ + (2 : ℕ) • C.leviRhoCompact) =
      compactLeviShiftedNorm cutLeft (cutCoord ξ ∘ a.symm ∘ Sum.inl) +
      compactLeviShiftedNorm cutRight (cutCoord ξ ∘ a.symm ∘ Sum.inr) :=
  (originalAdaptedCartan_compactLeviShiftedNorm n μ hμ d hd hadapt C ξ).trans
    (compactLeviShiftedNorm_ordered_product d a hl hr hsep (cutCoord ξ))
variable {U T : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup T] [Module ℂ T]
  (u : RationalRepresentation (compactLeviCoordinateAlgebra p (d ∘ a.symm ∘ Sum.inl)) U)
  (v : RationalRepresentation (compactLeviCoordinateAlgebra q (d ∘ a.symm ∘ Sum.inr)) T)
  (M : Representations.{0} (originalAdaptedGradingParabolic n μ hμ d hd hadapt).leviPair)
  (J : letI := productRationalTensor u v
    letI := corestrictRationalComodule
      (C := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d)
      (D := ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (d ∘ a.symm ∘ Sum.inl) ⊗[ℝ]
        compactLeviCoordinateAlgebra q (d ∘ a.symm ∘ Sum.inr)))
      (compactLeviProductComplexHopfEquiv d a hsep).toBialgHom.toCoalgHom M.coaction
    TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (d ∘ a.symm ∘ Sum.inl) ⊗[ℝ]
      compactLeviCoordinateAlgebra q (d ∘ a.symm ∘ Sum.inr))) (U ⊗[ℂ] T) M.V)
  (hJ : Function.Bijective J)

include hl hr hJ in
set_option maxHeartbeats 1100000 in
private theorem centralCut_matrixLowest_left
    (θ : LeviCompactType (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d)) (ξ : C.Weight)
    (hθ : C.IsLeviLowest M θ ξ) :
    centralCut_matrixLowest cutLeft u (cutCoord ξ ∘ a.symm ∘ Sum.inl) := by
  obtain ⟨τ, σ, hτ, hσ, ht, y, hy⟩ :=
    originalAdapted_orderedLeviType_factors (U := U) (V := T) (W := M.V)
      μ hμ d hd hadapt C a hl hr hsep
      u v M.coaction J hJ θ ξ hθ.1 hθ.2.1
  refine ⟨⟨τ, hτ, ht⟩, ?_⟩
  rintro τ' ζ ho ⟨x, hx⟩
  let b := cutCoord ξ ∘ a.symm ∘ Sum.inr
  let ζ' := originalNativeCompactWeight n (Sum.elim ζ b ∘ a)
  have hjoin := centralCut_join_coordinates a ζ b
  have hζ : cutCoord ζ' ∘ a.symm ∘ Sum.inl = ζ := hjoin.1
  have hb : cutCoord ζ' ∘ a.symm ∘ Sum.inr = b := hjoin.2
  obtain ⟨θ', ho', hh'⟩ := originalAdapted_orderedLeviType_join (U := U) (V := T) (W := M.V)
    μ hμ d hd hadapt C a hl hr hsep
    u v M.coaction J hJ τ' σ ho hσ ζ' x y (by rw [hζ]; exact hx) (by rw [hb]; exact hy)
  have hmin := hθ.2.2 θ' ζ' ho' hh'
  have hL := centralCut_orderedNorm μ hμ d hd hadapt C a hl hr hsep ξ
  have hR := (centralCut_orderedNorm μ hμ d hd hadapt C a hl hr hsep ζ').trans
    (congrArg₂ (fun z w ↦ compactLeviShiftedNorm cutLeft z + compactLeviShiftedNorm cutRight w) hζ hb)
  exact le_of_add_le_add_right (hL.symm.le.trans (hmin.trans hR.le))

include hl hr hJ in
set_option maxHeartbeats 1100000 in
private theorem centralCut_matrixLowest_join (ξ₁ : Fin p → ℂ) (ξ₂ : Fin q → ℂ)
    (h₁ : centralCut_matrixLowest cutLeft u ξ₁) (h₂ : centralCut_matrixLowest cutRight v ξ₂) :
    ∃ θ, C.IsLeviLowest M θ (originalNativeCompactWeight n (Sum.elim ξ₁ ξ₂ ∘ a)) := by
  let ξ := originalNativeCompactWeight n (Sum.elim ξ₁ ξ₂ ∘ a)
  have hjoin := centralCut_join_coordinates a ξ₁ ξ₂
  have hlξ : cutCoord ξ ∘ a.symm ∘ Sum.inl = ξ₁ := hjoin.1
  have hrξ : cutCoord ξ ∘ a.symm ∘ Sum.inr = ξ₂ := hjoin.2
  obtain ⟨τ, hτ, x, hx⟩ := h₁.1
  obtain ⟨σ, hσ, y, hy⟩ := h₂.1
  obtain ⟨θ, ho, hh⟩ := originalAdapted_orderedLeviType_join (U := U) (V := T) (W := M.V)
    μ hμ d hd hadapt C a hl hr hsep
    u v M.coaction J hJ τ σ hτ hσ ξ x y (by rw [hlξ]; exact hx) (by rw [hrξ]; exact hy)
  refine ⟨θ, ho, hh, ?_⟩
  intro θ' ζ hocc hhigh
  obtain ⟨τ', σ', hτ', hσ', hx', hy'⟩ := originalAdapted_orderedLeviType_factors
    (U := U) (V := T) (W := M.V) μ hμ d hd hadapt C a hl hr hsep u v M.coaction J hJ θ' ζ hocc hhigh
  have hL := (centralCut_orderedNorm μ hμ d hd hadapt C a hl hr hsep ξ).trans
    (congrArg₂ (fun z w ↦ compactLeviShiftedNorm cutLeft z + compactLeviShiftedNorm cutRight w) hlξ hrξ)
  have hR := centralCut_orderedNorm μ hμ d hd hadapt C a hl hr hsep ζ
  have hcomp := add_le_add (h₁.2 τ' _ hτ' hx') (h₂.2 σ' _ hσ' hy')
  exact hL.le.trans (hcomp.trans hR.symm.le)

end OrderedMinimum

set_option maxHeartbeats 800000 in
private theorem centralCut_inverseTensor_lowest
    (M : Representations.{0} (originalGradedLeviPair r (signedContent η))) (N : Representations.{0} Pₑ)
    (ξ₁ : Fin r → ℂ) (ξ₂ : Fin k → ℂ)
    (h₁ : centralCut_matrixLowest (signedContent η) M.coaction ξ₁)
    (h₂ : centralCut_matrixLowest (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr) N.coaction ξ₂) :
    let W := (intermediateProductEquiv).inverse.obj (productPairTensor
      (originalGradedLeviPair r (signedContent η)) Pₑ (centralCut_fineProduct_separate μ) M N)
    ∃ θ, (Cm).IsLeviLowest W θ
      (originalNativeCompactWeight n (Sum.elim ξ₁ ξ₂ ∘ zeroFirstProductAxes c)) := by
  intro W
  let m := intermediateValue ∘ signedContent μ
  let a := zeroFirstProductAxes c
  let hl : StrictMono (fun i : Fin r ↦ a.symm (.inl i)) := zeroContentProductAxes_zero_mono c
  let hr : StrictMono (fun i : Fin k ↦ a.symm (.inr i)) := zeroContentProductAxes_nonzero_mono c
  let d₁ := signedContent η
  let d₂ := c ∘ a.symm ∘ Sum.inr
  have hlm : m ∘ a.symm ∘ Sum.inl = d₁ := centralContentIntermediate_central μ hμ
  have hrm : m ∘ a.symm ∘ Sum.inr = d₂ := centralContentIntermediate_exterior μ
  obtain ⟨J, hJ⟩ := originalGradedLeviProduct_inverse_compactTensor m a
    (centralIntermediateCompact_separation μ) (centralIntermediateGrade_disjoint μ)
    d₁ d₂ hlm hrm M N (centralCut_fineProduct_separate μ)
  exact centralCut_matrixLowest_join μ hμ m hm
    (originalContentTransform_adapted n μ hμ intermediateValue centralContentIntermediateValue_monotone
      centralContentIntermediateValue_odd) Cm a hl hr (centralIntermediateCompact_separation μ)
    (U := M.V) (T := N.V) (regradeCompactAction hlm M.coaction) (regradeCompactAction hrm N.coaction)
    W J hJ ξ₁ ξ₂ (centralCut_matrixLowest_regrade hlm M.coaction ξ₁ h₁)
    (centralCut_matrixLowest_regrade hrm N.coaction ξ₂ h₂)

set_option maxHeartbeats 650000 in
private theorem centralCut_inverseTensor_admissible
    (M : Representations.{0} (originalGradedLeviPair r (signedContent η))) (N : Representations.{0} Pₑ)
    (hi : M.IsIrreducible) (hj : N.IsIrreducible) (hu : M.IsHarishChandra) (hv : N.IsHarishChandra) :
    let W := (intermediateProductEquiv).inverse.obj (productPairTensor
      (originalGradedLeviPair r (signedContent η)) Pₑ (centralCut_fineProduct_separate μ) M N)
    W.IsHarishChandra ∧ W.IsIrreducible := by
  let d₁ := signedContent η
  let d₂ := c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr
  have hprod := productPairTensor_harishChandra
    (A := compactLeviCoordinateAlgebra r d₁) (B := compactLeviCoordinateAlgebra k d₂)
    («P» := originalGradedLeviPair r d₁) («Q» := Pₑ) M N
    (compactLeviRealPointHom r d₁) (compactLeviRealPointHom k d₂)
    (compactLeviRealPointHom_separating r d₁) (compactLeviRealPointHom_separating k d₂)
    (centralCut_fineProduct_separate μ) hi hj hu hv
  exact centralContentIntermediate_productEquivalence_inverse_admissibility μ hμ
    (productPairTensor (originalGradedLeviPair r d₁) Pₑ (centralCut_fineProduct_separate μ) M N)
    hprod.1 hprod.2
set_option maxHeartbeats 1400000 in
/-- The intermediate tensor belongs to the indicated admissible packet. -/
theorem centralCut_intermediate_lowest
    (h23 : ABPTV.Theorem23Statement P)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).IsIrreducible)
    (hδ : (centralWeights).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).coaction δ)
    (hwt : (centralWeights).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (η i : ℂ)))) :
    let B := originalContentBottomLayerInput r η hη hcentral Y δ hY hδ hwt
    let M := (B.selectedLevi h23).inducing
    let Vₑ : Representations.{0} Pₑ := L.Y
    let W := centralCut_intermediateTensor μ hμ hcentral hc M Vₑ
    InLeviAdmissiblePacket Cm (@Sub.sub (Module.Dual ℂ (originalNativeCompactCartan n)) inferInstance α ((Am).rhoU.comp (Cm).includeCompact)) W := by
  intro B M Vₑ W
  let Z := B.selectedLevi h23
  let a := zeroFirstProductAxes c
  let ξ₁ := originalNativeCompactWeightCoordinates r Z.lowestWeight
  let ξ₂ := originalNativeCompactWeightCoordinates n Zc.lowestWeight ∘ a.symm ∘ Sum.inr
  let ξ : (Cm).Weight := originalNativeCompactWeight n (Sum.elim ξ₁ ξ₂ ∘ a)
  have hW := centralCut_inverseTensor_admissible μ hμ M Vₑ Z.irreducible L.Y_irreducible
    Z.harishChandra L.Y_harishChandra
  have h₁ := centralCut_matrixLowest_of_lowest η hη (signedContent η) hcentral
    (originalContentGrading_adapted r η hη) (originalContentBottomLayerCartan r η hη hcentral)
    M Z.lowestType Z.lowestWeight Z.lowest
  have h₂ := centralCut_matrixLowest_left μ hμ c hc
    (originalContentTransform_adapted n μ hμ centralContentValue centralContentValue_monotone
      centralContentValue_odd) Cc axes (zeroContentProductAxes_nonzero_mono c)
    (zeroContentProductAxes_zero_mono c)
    (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij))
    (U := L.Y.V) (T := L.W.V) L.Y.coaction L.W.coaction Zc.inducing L.E L.E_bijective
    Zc.lowestType Zc.lowestWeight Zc.lowest
  obtain ⟨θ, hθ⟩ := centralCut_inverseTensor_lowest μ hμ hc M Vₑ ξ₁ ξ₂ h₁ h₂
  have hshift := centralCut_intermediate_shift μ hμ hcentral hc Z.lowestWeight Zc.lowestWeight
    Z.weight_shift Zc.weight_shift
  have hpkt := (Cm).isLeviLambdaA_of_weightShift ωμ ξ α
    (contentTransformBottomCartan_isLambdaA n μ hμ intermediateValue centralContentIntermediateValue_monotone
      centralContentIntermediateValue_odd hm)
    (contentTransformBottomCartan_contains n μ hμ intermediateValue centralContentIntermediateValue_monotone
      centralContentIntermediateValue_odd hm) hshift
  exact ⟨hW.1, hW.2, θ, ξ, hθ, hpkt⟩

theorem centralCut_tensor_inclusion
    {G₁ G₂ G₃ U₁ U₂ U₃ : Type} [Zero G₂]
    [AddCommGroup U₁] [Module ℂ U₁] [AddCommGroup U₂] [Module ℂ U₂]
    [AddCommGroup U₃] [Module ℂ U₃] (a : G₁ → Module.End ℂ U₁)
    (b₂ : G₂ → Module.End ℂ U₂) (a₃ : G₃ → Module.End ℂ U₃)
    (e : G₁ × G₂ → G₃) (T : U₁ ⊗[ℂ] U₂ ≃ₗ[ℂ] U₃)
    (hz : b₂ 0 = 0)
    (hT : ∀ x y v w, T (a x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] b₂ y w) =
      a₃ (e (x,y)) (T (v ⊗ₜ[ℂ] w))) (u : U₂) (hu : u ≠ 0) :
    ∃ f : U₁ →ₗ[ℂ] U₃, Function.Injective f ∧
      ∀ x v, f (a x v) = a₃ (e (x,0)) (f v) := by
  refine ⟨T.toLinearMap.comp ((TensorProduct.mk ℂ U₁ U₂).flip u),
    T.injective.comp (centralCut_tensor_injective (U := U₁) hu), ?_⟩
  intro x v
  have h := hT x 0 v u
  rw [hz, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero] at h
  exact h

set_option maxHeartbeats 1600000 in
theorem centralCut_intermediate_actions
    (M : Representations.{0} (Qᵢ).leviPair) (Vₑ : Representations.{0} Pₑ) :
    let W := centralCut_intermediateTensor μ hμ hcentral hc M Vₑ
    let A₁ := compactLeviCoordinateAlgebra r (signedContent η)
    let A₂ := compactLeviCoordinateAlgebra k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
    let φ := centralCut_fineAmbientCoordinate μ hμ
    ∃ T : M.V ⊗[ℂ] Vₑ.V ≃ₗ[ℂ] W.V,
      (∀ (x : (Qᵢ).l) (y : originalGradedLevi k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr))
          (v : M.V) (w : Vₑ.V),
        T (M.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Vₑ.action y w) = W.action (E (x,y)) (T (v ⊗ₜ[ℂ] w))) ∧
      ∀ p : (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐ[ℂ] ℂ,
        let p₀ := p.comp φ.toBialgHom.toAlgHom
        let p₁ := p.comp (productCoordinateInl A₁ A₂).toAlgHom
        let p₂ := p.comp (productCoordinateInr A₁ A₂).toAlgHom
        p₀.comp (centralContentIntermediate_fineCompactMap μ hμ).toAlgHom = p₁ ∧
        ∀ v w, atPoint p₀ W.coaction (T (v ⊗ₜ[ℂ] w)) =
          T (atPoint p₁ M.coaction v ⊗ₜ[ℂ] atPoint p₂ Vₑ.coaction w) := by
  intro W A₁ A₂ φ
  have h := centralCut_regradedTensor
    (intermediateValue ∘ signedContent μ) (zeroFirstProductAxes c)
    (centralIntermediateCompact_separation μ)
    (centralIntermediateGrade_disjoint μ) _ _ (centralContentIntermediate_central μ hμ)
    (centralContentIntermediate_exterior μ) M Vₑ (centralCut_fineProduct_separate μ)
  obtain ⟨T, hLie, hPoint⟩ := h
  refine ⟨T, ?_, ?_⟩
  · intro x y v w
    exact hLie x y v w
  · intro p
    exact hPoint p

end IntermediateSelection

end ClassicalFPP.SectionFour
