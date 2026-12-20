import ClassicalFPP.OrdinaryDiscretePlaneCartanFunctionals
import ClassicalFPP.SectionFourCentralLinearLeviParameters
import ClassicalFPP.SectionFourOrdinaryPlaneRho
import ClassicalFPP.OrientedSl2Root
import ClassicalFPP.PositiveRootSubalgebraSigns
import ClassicalFPP.EnvelopingActionScalarShift

/-! The Cartan eigenfunctionals of the normalized inducing coefficient of Lemma 4.4. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.OrdinaryInduction
open scoped Classical TensorProduct

set_option autoImplicit false
set_option cleanup.letToHave false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem lowestCoefficient_oriented_zero
    {B g I : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [Fintype I] [DecidableEq I] {P : AlgebraicPair B g} {Z : PairModule P}
    {k : I → ℕ} {plane : I → g →ₗ⁅ℂ⁆ planeLie}
    {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B} {χ : GroupLike ℂ B}
    (R : DiscretePlaneTensorRealization Z k plane compact χ) (ε : I → Bool)
    (x : g) (v : Z.V) (h : ∀ i, ∃ b : ℂ, plane i x = b • (if ε i then planeE else planeF)) :
    R.lowestCoefficient ε (Z.action x v) = 0 := by
  obtain ⟨b, hb⟩ := Classical.axiomOfChoice h
  have hroot (i : I) :
      plane i x = (0 : ℂ) • planeH + b i • (if ε i then planeE else planeF) := by
    rw [zero_smul, zero_add]
    exact hb i
  simpa using R.lowestCoefficient_action ε x (fun _ ↦ 0) b hroot v

private theorem normalizedCoefficient_action_generic
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : AlgebraicPair A g} {L : AlgebraicPair B l}
    (N : NormalizedData P L) (Z : PairModule.{0} L)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (X : N.parabolicData.parabolic) (v : Z.V) :
    (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action X v =
      Z.action (N.parabolicData.projection X) v + N.halfDensity.differential X • v +
        χ.differential X • v := by
  have hfirst := pairCharacterTwist_action χ (N.inflationFunctor.obj Z) X v
  have hsecond := pairCharacterTwist_action N.halfDensity
    ((PairModule.restrictLieFunctor N.parabolicData.projection
      N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint).obj Z) X v
  exact hfirst.trans (congrArg (fun w : Z.V ↦ w + χ.differential X • v) hsecond)

private theorem normalizedCoefficient_action
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : AlgebraicPair A g} {L : AlgebraicPair B l}
    (N : NormalizedData P L) (Z : PairModule.{0} L)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (X : N.parabolicData.parabolic) (Y : l) (hp : N.parabolicData.projection X = Y)
    (F : Z.V →ₗ[ℂ] ℂ) (v : Z.V) (a b c : ℂ)
    (hF : F (Z.action Y v) = a * F v)
    (hb : N.halfDensity.differential X = b) (hc : χ.differential X = c) :
    F ((pairCharacterTwist χ (N.inflationFunctor.obj Z)).action X v) =
      (a + b + c) * F v := by
  rw [normalizedCoefficient_action_generic N Z χ X v, hp, hb, hc]
  simp only [map_add, map_smul, hF, add_mul, smul_eq_mul]

private theorem separate_normalized_action
    {A B g l I S : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l] [Fintype I] [DecidableEq I]
    {P : AlgebraicPair A g} {L : AlgebraicPair B l}
    (N : NormalizedData P L) (Z : PairModule.{0} L)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (i : l → N.parabolicData.parabolic) (hi : ∀ Y, N.parabolicData.projection (i Y) = Y)
    {plane : I → l →ₗ⁅ℂ⁆ planeLie} {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
    {δ : GroupLike ℂ B} (R : DiscretePlaneTensorRealization Z (fun _ : I ↦ 2) plane compact δ)
    (hplane : ∀ (q : I) (a : planeLie), ∃ x : l,
      plane q x = a ∧ ∀ j, j ≠ q → plane j x = 0)
    (e : S ≃ I) (v : Z.V) :
    let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
    (∀ (ε : S → Bool) (u : UniversalEnvelopingAlgebra ℂ N.parabolicData.parabolic),
      R.lowestCoefficient (ε ∘ e.symm) (UniversalEnvelopingAlgebra.lift ℂ W.action u v) = 0) →
      v = 0 := by
  intro W hv
  let D : N.parabolicData.parabolic →ₗ⁅ℂ⁆ Module.End ℂ Z.V := W.action
  let c (Y : l) := N.halfDensity.differential (i Y) + χ.differential (i Y)
  have hshift (Y : l) :
      Z.action Y = D (i Y) - algebraMap ℂ (Module.End ℂ Z.V) (c Y) := by
    apply LinearMap.ext
    intro w
    have ha : D (i Y) w = Z.action (N.parabolicData.projection (i Y)) w +
        N.halfDensity.differential (i Y) • w + χ.differential (i Y) • w :=
      normalizedCoefficient_action_generic N Z χ (i Y) w
    rw [hi Y] at ha
    change Z.action Y w = D (i Y) w - c Y • w
    rw [ha]
    dsimp only [c]
    rw [add_smul]
    abel
  have hsub := envelopingRange_le_of_scalarShift Z.action D i c hshift
  refine R.lowestCoefficients_separate (fun _ ↦ by decide) hplane v ?_
  intro ε u
  have hm := hsub (show UniversalEnvelopingAlgebra.lift ℂ Z.action u ∈ _ from ⟨u, rfl⟩)
  obtain ⟨w, hw⟩ := hm
  have he : (ε ∘ e) ∘ e.symm = ε := funext fun q ↦ congrArg ε (e.apply_symm_apply q)
  have hh : R.lowestCoefficient ((ε ∘ e) ∘ e.symm)
      (UniversalEnvelopingAlgebra.lift ℂ D w v) = 0 := hv (ε ∘ e) w
  rw [he] at hh
  exact (congrArg (fun A : Module.End ℂ Z.V ↦ R.lowestCoefficient ε (A v)) hw).symm.trans hh

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (η : Fin n → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
private local instance commonCartan_isCartan : (G).cartan.IsCartanSubalgebra := (G).isCartan
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "P" => centralOriginalOrdinaryLeviPair s hs hpos η hη hlen hform
local notation "C" => centralLinearLeviCoordinates s hs hpos η hη hlen hform
local notation "F" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "I" => LinearLeviPlaneIndices (F)

variable (J : SRV.InductionGeometry
    (centralOriginalCartanGeometry s hs hpos η hη hlen hform)
    (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
    (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))
    {Z : PairModule.{0} J.leviPair} {χ : GroupLike ℂ (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)}
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (LinearLeviCoordinates.plane
        (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
        (centralOriginalOrdinaryLeviPair s hs hpos η hη hlen hform)
        (centralLinearLeviCoordinates s hs hpos η hη hlen hform))
      (centralLinearLeviCoordinates s hs hpos η hη hlen hform).compact χ)

local notation "N" => J.data.outer

private theorem scalarDifferential_zero_of_root
    {l : Type*} [LieRing l] [LieAlgebra ℂ l]
    {X H : l} {c : ℂ} (hc : c ≠ 0) (hbr : ⁅H, X⁆ = c • X)
    (D : l →ₗ⁅ℂ⁆ ℂ) : D X = 0 := by
  have he := (D.map_lie H X).symm.trans (congrArg D hbr)
  change D H * D X - D X * D H = D (c • X) at he
  rw [mul_comm (D H), sub_self, map_smul, smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hc

private theorem bracket_eq_smul_of_root
    {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (α : h → ℂ) (H : h) (X : g) (hX : X ∈ rootSpace h α) :
    ⁅H.val, X⁆ = α H • X :=
  IsKilling.lie_eq_smul_of_mem_rootSpace hX H

private theorem normalizedCoefficient_strictRoot_generic
    {Areal B Oc Tc g₀ : Type} [CommRing Areal] [HopfAlgebra ℝ Areal]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    [CommRing B] [HopfAlgebra ℂ B] [CommRing Oc] [HopfAlgebra ℂ Oc]
    [CommRing Tc] [HopfAlgebra ℂ Tc] {P₀ : CartanPair Areal g₀}
    {Q : ProperThetaStableParabolic P₀ B} {D : CompactWeightData P₀}
    {C₀ : BottomLayerCartan D Q} {α₀ : Module.Dual ℂ D.h}
    {G₀ : SRV.CartanGeometry Q D C₀ α₀} (J₀ : SRV.InductionGeometry G₀ Oc Tc)
    (Z₀ : PairModule.{0} J₀.leviPair) (ν : Module.Dual ℂ G₀.splitSpace)
    (β : G₀.cartan.root) (hβ : 0 < (β.1 J₀.ordinaryGrading).re)
    (X : J₀.data.outer.parabolicData.parabolic) (hX : X.val ∈ rootSpace G₀.cartan β.1)
    (v : Z₀.V) :
    (pairCharacterTwist (J₀.data.outerSplit.character ν) ((J₀.data.outer).inflationFunctor.obj Z₀)).action X v = 0 := by
  letI := G₀.isCartan
  have hbr : ⁅J₀.outerCartanLift J₀.ordinaryGrading, X⁆ = β.1 J₀.ordinaryGrading • X :=
    Subtype.ext (bracket_eq_smul_of_root G₀.cartan β.1 J₀.ordinaryGrading X.val hX)
  have hrad : X.val ∈ positiveRootSubalgebra G₀.cartan J₀.ordinaryGrading :=
    (rootSpace_le_positiveRootSubalgebra_iff G₀.cartan J₀.ordinaryGrading β).mpr hβ hX
  have hproj := (J₀.outer_kernel X).mpr hrad
  have hne : β.1 J₀.ordinaryGrading ≠ 0 := fun hz ↦ by simpa [hz] using hβ
  have hχ := scalarDifferential_zero_of_root hne hbr
  rw [normalizedCoefficient_action_generic J₀.data.outer Z₀ (J₀.data.outerSplit.character ν) X v, hproj,
    hχ J₀.data.outer.halfDensity.differential, hχ (J₀.data.outerSplit.character ν).differential]
  change Z₀.action 0 v + (0 : ℂ) • v + (0 : ℂ) • v = (0 : Z₀.V)
  simp only [map_zero, LinearMap.zero_apply, zero_smul, add_zero]

/-- The nilradical of the ordinary parabolic annihilates the inducing
coefficient, including both characters used in its normalization. -/
theorem centralOrdinary_normalizedCoefficient_strictRoot
    (ν : Module.Dual ℂ (G).splitSpace) (β : (G).cartan.root)
    (hβ : 0 < (β.1 J.ordinaryGrading).re)
    (X : (N).parabolicData.parabolic) (hX : X.val ∈ rootSpace (G).cartan β.1)
    (v : Z.V) :
    (pairCharacterTwist (J.data.outerSplit.character ν) ((N).inflationFunctor.obj Z)).action X v = 0 :=
  normalizedCoefficient_strictRoot_generic J Z ν β hβ X hX v

/-- The compact parameter of an actual paired plane is half the
difference of the two common Cartan coordinates on that plane. -/
theorem centralOrdinary_compactParameter_coordinate_difference
    (H : (G).cartan) (q : I) :
    let a := centralSplitAxisRepresentative s q.val
    let z := centralCommonCartanCoordinates s hs H
    LinearLeviCoordinates.compactParameter (F) (P) (C) q
      (LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H) = (z a - z a.rev) / 2 := by
  intro a z
  let m := LinearLeviCoordinates.plane (F) (P) (C) q
  let i := LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi
  let p := m.comp i
  have hq : q.val.val < s := (centralLinearLevi_plane_iff s hs q.val).mp q.property
  let d := centralAntiComponent s hs z
  let u (k : Fin n) := (d k).re
  let v (k : Fin n) := (d k).im
  have hu (k : Fin n) : u (centralPairedAxes s hs k) = -u k :=
    congrArg Complex.re (centralAntiComponent_paired s hs z k)
  have hv (k : Fin n) : v (centralPairedAxes s hs k) = -v k :=
    congrArg Complex.im (centralAntiComponent_paired s hs z k)
  let Hs : (G).cartan := ⟨centralInvariantLift s hs z,
    centralComplexSplitSpan_le_commonCartan s hs (centralInvariantLift_mem_splitSpan s hs z)⟩
  let Hu : (G).cartan := ⟨originalNativeParameterElement n u,
    centralParameter_mem_commonCartan s hs u hu⟩
  let Hv : (G).cartan := ⟨originalNativeParameterElement n v,
    centralParameter_mem_commonCartan s hs v hv⟩
  have hH : H = Hs + (Hu + Complex.I • Hv) := by
    apply Subtype.ext
    have hz : (centralCommonCoordinates s hs H.val).val.toBlocks₁₁.diag = z := by
      funext k
      exact (centralCommonCartanCoordinates_apply s hs H k).symm
    have h := centralCommonCartan_decomposition s hs H
    dsimp only at h
    rw [hz] at h
    change H.val = centralInvariantLift s hs z + centralAntiLift s hs z
    exact h
  have h0 : p Hs = 0 := by
    have hisolated := LinearLeviCoordinates.exists_isolated_plane (F) (C) q planeE
    obtain ⟨Y, hY, _⟩ := hisolated
    have hcomm : ⁅i Hs, Y⁆ = 0 := by
      apply Subtype.ext
      exact centralComplexSplitSpan_central_in_ordinaryLevi s hs
        ⟨Hs.val, centralInvariantLift_mem_splitSpan s hs z⟩ Y
    have he := congrArg m hcomm
    rw [m.map_lie, map_zero] at he
    change ⁅p Hs, m Y⁆ = 0 at he
    rw [show m Y = planeE from hY] at he
    let c := LinearLeviCoordinates.compactParameter (F) (P) (C) q (i Hs)
    have hc : p Hs = c • planeH :=
      centralLinearLevi_cartan_smul_H s hs hpos η hη hlen hform Hs q
    rw [hc, smul_lie, plane_sl2.lie_h_e_smul ℂ, smul_smul] at he
    have hmul : c * (2 : ℂ) = 0 := (smul_eq_zero.mp he).resolve_right plane_sl2.e_ne_zero
    have hc₀ : c = 0 := (mul_eq_zero.mp hmul).resolve_right (by norm_num)
    rw [hc, hc₀, zero_smul]
  have hp (l : Fin n → ℝ) (hl : ∀ k, l (centralPairedAxes s hs k) = -l k)
      (K : (G).cartan) (hK : K.val = originalNativeParameterElement n l) :
      p K = (l a : ℂ) • planeH :=
    (centralLinearLevi_plane_apply s hs hpos η hη hlen hform q (i K)).trans
      (centralOrdinaryDerivedPlaneProjection_parameter s hs l hl (i K) hK q.val hq)
  have hjoined : (u a : ℂ) + Complex.I * (v a : ℂ) = d a := by
    simpa only [u, v, mul_comm] using Complex.re_add_im (d a)
  have hprojection : p H = d a • planeH := by
    rw [hH, map_add, map_add, map_smul, h0, hp u hu Hu rfl, hp v hv Hv rfl, zero_add,
      smul_smul, ← add_smul, hjoined]
  have ha : centralPairedAxes s hs a = a.rev := by
    rw [centralPairedAxes_apply]
    exact if_pos (Or.inl (show a.val < s from hq))
  change planeIsotropicLieMatrix (p H) 0 0 = _
  rw [hprojection, map_smul, planeIsotropicLieMatrix_H]
  simp [d, centralAntiComponent, ha]

/-- On a positive root space of the oriented ordinary Levi, every
plane component lies in its chosen positive root line. The lowest
tensor coefficient therefore vanishes on the normalized root action. -/
theorem centralOrdinary_normalizedLowestCoefficient_leviRoot
    (ε : Fin s → Bool) (ν : Module.Dual ℂ (G).splitSpace) (β : (G).cartan.root)
    (hβ₀ : (β.1 J.ordinaryGrading).re = 0)
    (hβ : 0 < (β.1 (centralOrdinaryPlaneOrientation hs ε)).re)
    (X : (N).parabolicData.parabolic) (hX : X.val ∈ rootSpace (G).cartan β.1)
    (v : Z.V) :
    let e : Fin s ≃ I := centralLinearLeviPlaneEquiv s hs hpos hlen
    let W : PairModule.{0} ((N).parabolicData.parabolicPair) :=
      pairCharacterTwist (J.data.outerSplit.character ν) ((N).inflationFunctor.obj Z)
    R.lowestCoefficient (ε ∘ e.symm) (W.action X v) = 0 := by
  intro e W
  let H := centralOrdinaryPlaneOrientation hs ε
  let i := LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi
  let eigenvalue := β.1 H
  let φ := ε ∘ e.symm
  have hβzero : β.1 J.ordinaryGrading = 0 :=
    Complex.ext hβ₀ (J.ordinaryGrading_roots_real β)
  have hbrGrading := bracket_eq_smul_of_root (G).cartan β.1 J.ordinaryGrading X.val hX
  have hbrAmbient := bracket_eq_smul_of_root (G).cartan β.1 H X.val hX
  have hlevi : X.val ∈ (G).levi := by
    apply (congrArg (fun U : LieSubalgebra ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) ↦
      X.val ∈ U) J.ordinaryGrading_levi).mp
    change ⁅J.ordinaryGrading.val, X.val⁆ = 0
    rw [hbrGrading, hβzero, zero_smul]
  let Y : (G).levi := ⟨X.val, hlevi⟩
  have hp : (N).parabolicData.projection X = Y := J.outer_retraction Y
  have hbr : ⁅J.outerCartanLift H, X⁆ = eigenvalue • X := by
    apply Subtype.ext
    exact hbrAmbient
  have hL : ⁅i H, Y⁆ = eigenvalue • Y := by
    apply Subtype.ext
    exact hbrAmbient
  have hplane (q : I) : ∃ b : ℂ, LinearLeviCoordinates.plane (F) (P) (C) q Y =
      b • (if φ q then planeE else planeF) := by
    let p := LinearLeviCoordinates.plane (F) (P) (C) q
    have hc := centralOrdinary_compactParameter_coordinate_difference hs hpos η hη hlen hform H q
    dsimp only at hc
    have haxis : centralSplitAxisRepresentative s q.val = centralOrdinaryPlaneAxis hs (e.symm q) := rfl
    rw [haxis, centralOrdinaryPlaneOrientation_difference hs ε] at hc
    have hH : p (i H) = (if φ q then (1 / 2 : ℂ) else -1 / 2) • planeH := by
      rw [centralLinearLevi_cartan_smul_H s hs hpos η hη hlen hform H q, hc]
      simp only [φ, Function.comp_apply]
      split <;> simp
    have hh := congrArg p hL
    rw [p.map_lie, map_smul, hH] at hh
    exact sl2_exists_smul_orientedRoot_of_lie plane_sl2 plane_sl2_spans (φ q) (p Y) eigenvalue hβ hh
  have hpositive : 0 < eigenvalue.re := hβ
  have hne : eigenvalue ≠ 0 := fun he ↦ by simpa only [he, Complex.zero_re, lt_self_iff_false] using hpositive
  have hχ := scalarDifferential_zero_of_root (l := (N).parabolicData.parabolic)
    (X := X) (H := J.outerCartanLift H) hne hbr
  have hz := lowestCoefficient_oriented_zero R φ Y v hplane
  exact (normalizedCoefficient_action (N) Z (J.data.outerSplit.character ν) X Y hp
    (R.lowestCoefficient φ) v 0 0 0 (hz.trans (zero_mul _).symm)
    (hχ (N).halfDensity.differential) (hχ (J.data.outerSplit.character ν).differential)).trans
    (by rw [zero_add, zero_add, zero_mul])

/-- On the common Cartan the normalized coefficient has the sum of the
chosen signed degree-two weights, the modular half-density, and the
continuous inducing differential as its eigenvalue. -/
theorem centralOrdinary_normalizedLowestCoefficient_cartan
    (ε : I → Bool) (ν : Module.Dual ℂ (G).splitSpace)
    (H : (G).cartan) (v : Z.V) :
    let Y : (N).parabolicData.parabolic := J.outerCartanLift H
    let L : (G).levi := LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H
    let W : PairModule.{0} ((N).parabolicData.parabolicPair) :=
      pairCharacterTwist (J.data.outerSplit.character ν) ((N).inflationFunctor.obj Z)
    R.lowestCoefficient ε (W.action Y v) =
      ((∑ q : I, (if ε q then (2 : ℂ) else -2) *
        LinearLeviCoordinates.compactParameter (F) (P) (C) q L) +
        (N).halfDensity.differential Y + ν (J.splitProjection H.val)) *
          R.lowestCoefficient ε v := by
  intro Y L W
  let a (q : I) := LinearLeviCoordinates.compactParameter (F) (P) (C) q L
  have hplane (q : I) : LinearLeviCoordinates.plane (F) (P) (C) q L =
      a q • planeH + (0 : ℂ) • (if ε q then planeE else planeF) := by
    simpa only [zero_smul, add_zero] using
      centralLinearLevi_cartan_smul_H s hs hpos η hη hlen hform H q
  have hc := R.lowestCoefficient_action ε L a (fun _ ↦ 0) hplane v
  have hp : (N).parabolicData.projection Y = L := J.outer_retraction L
  have hν : (J.data.outerSplit.character ν).differential Y =
      ν (J.splitProjection H.val) :=
    (J.data.outerSplit.differential ν Y).trans (congrArg ν (J.outer_split Y))
  exact normalizedCoefficient_action (N) Z (J.data.outerSplit.character ν) Y L hp
    (R.lowestCoefficient ε) v _ _ _ (by simpa only [Nat.cast_ofNat] using hc) rfl hν

/-- For the refined chamber the Cartan eigenvalue of the normalized
coefficient is the infinitesimal parameter plus the full half-sum of
positive roots. Each discrete plane shifts its two coordinates by
opposite signed halves. -/
theorem centralOrdinary_normalizedLowestCoefficient_refinedCartan
    (ε : Fin s → Bool) (ν : Module.Dual ℂ (G).splitSpace)
    (H₀ : (G).cartan) (hreg : ∀ β : (G).cartan.root, (β.1 H₀).re ≠ 0)
    (hsign : ∀ β : (G).cartan.root, 0 < (β.1 H₀).re ↔
      0 < (β.1 J.ordinaryGrading).re ∨ (β.1 J.ordinaryGrading).re = 0 ∧
        0 < (β.1 (centralOrdinaryPlaneOrientation hs ε)).re)
    (H : (G).cartan) (v : Z.V) :
    let z : Fin n → ℂ := centralCommonCartanCoordinates s hs H
    let a : Fin s → Fin n := centralOrdinaryPlaneAxis hs
    let e : Fin s ≃ I := centralLinearLeviPlaneEquiv s hs hpos hlen
    let f : Z.V →ₗ[ℂ] ℂ := R.lowestCoefficient (ε ∘ e.symm)
    let W : PairModule.{0} ((N).parabolicData.parabolicPair) :=
      pairCharacterTwist (J.data.outerSplit.character ν) ((N).inflationFunctor.obj Z)
    f (W.action (J.outerCartanLift H) v) =
      (ν (J.splitProjection H.val) + (1 / 2 : ℂ) * (∑ q : Fin s,
        if ε q then z (a q) - z (a q).rev else z (a q).rev - z (a q)) +
        (PositiveCartan.mk (G).cartan H₀ hreg).rho H) * f v := by
  intro z a e f W
  let L : (G).levi := LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H
  let d (q : Fin s) := if ε q then z (a q) - z (a q).rev else z (a q).rev - z (a q)
  have hsums : (∑ q : I, (if ε (e.symm q) then (2 : ℂ) else -2) *
      LinearLeviCoordinates.compactParameter (F) (P) (C) q L) = ∑ q, d q := by
    symm
    apply Fintype.sum_equiv e
    intro q
    rw [e.symm_apply_apply, centralOrdinary_compactParameter_coordinate_difference
      hs hpos η hη hlen hform H (e q)]
    have haxis : centralSplitAxisRepresentative s (e q).val = a q := rfl
    rw [haxis]
    dsimp only [d, z]
    split_ifs <;> ring
  have hr := centralOrdinary_refined_rho_sub_halfDensity hs hpos η hη hlen hform J ε H₀ hreg hsign H
  change _ - _ = (1 / 2 : ℂ) * ∑ q, d q at hr
  have hw := centralOrdinary_normalizedLowestCoefficient_cartan hs hpos η hη hlen hform
    J R (ε ∘ e.symm) ν H v
  change f (W.action (J.outerCartanLift H) v) =
    ((∑ q : I, (if ε (e.symm q) then (2 : ℂ) else -2) *
      LinearLeviCoordinates.compactParameter (F) (P) (C) q L) +
      (N).halfDensity.differential (J.outerCartanLift H) + ν (J.splitProjection H.val)) * f v at hw
  rw [hw, hsums]
  congr 1
  linear_combination -hr

private theorem positive_vanishing_of_root_spaces
    {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (p : LieSubalgebra ℂ g) (hn : positiveRootSubalgebra h H ≤ p)
    (f : p →ₗ[ℂ] ℂ)
    (hf : ∀ β : h.root, 0 < (β.1 H).re →
      ∀ Y : p, Y.val ∈ rootSpace h β.1 → f Y = 0)
    (X : positiveRootSubalgebra h H) : f (LieSubalgebra.inclusion hn X) = 0 := by
  let d := f.comp (LieSubalgebra.inclusion hn).toLinearMap
  have hk : ⊤ ≤ d.ker := by
    refine (ParabolicPBW.root_vectors_span_subalgebra h (positiveRootSubalgebra h H)
      {α | 0 < (α H).re} (by
        simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule, Set.mem_ofPred_eq])).trans
      (Submodule.span_le.mpr ?_)
    rintro Y ⟨α, hα, hY⟩
    by_cases hz : Y = 0
    · rw [hz]; exact d.ker.zero_mem
    have hspace : rootSpace h (α : h → ℂ) ≠ ⊥ := by
      intro he
      rw [he, LieSubmodule.mem_bot] at hY
      apply hz
      apply Subtype.ext
      change Y.val = (0 : g)
      exact hY
    let w : Weight ℂ h g := ⟨α, hspace⟩
    have hw : w.IsNonZero := by
      intro he
      have hz' : α H = 0 := congrFun he H
      exact (ne_of_gt (show 0 < (α H).re from hα)) (congrArg Complex.re hz')
    let β : h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
    exact LinearMap.mem_ker.mpr (hf β hα (LieSubalgebra.inclusion hn Y) hY)
  exact LinearMap.mem_ker.mp (show X ∈ d.ker from hk Submodule.mem_top)

/-- The chosen tensor coefficient annihilates the action of the full
positive root subalgebra of the refined chamber. -/
theorem centralOrdinary_normalizedLowestCoefficient_positive
    (ε : Fin s → Bool) (ν : Module.Dual ℂ (G).splitSpace) (H₀ : (G).cartan)
    (hn : positiveRootSubalgebra (G).cartan H₀ ≤ (N).parabolicData.parabolic)
    (hsign : ∀ β : (G).cartan.root, 0 < (β.1 H₀).re ↔
      0 < (β.1 J.ordinaryGrading).re ∨ (β.1 J.ordinaryGrading).re = 0 ∧
        0 < (β.1 (centralOrdinaryPlaneOrientation hs ε)).re)
    (X : positiveRootSubalgebra (G).cartan H₀) (v : Z.V) :
    let e : Fin s ≃ I := centralLinearLeviPlaneEquiv s hs hpos hlen
    let W : PairModule.{0} ((N).parabolicData.parabolicPair) :=
      pairCharacterTwist (J.data.outerSplit.character ν) ((N).inflationFunctor.obj Z)
    R.lowestCoefficient (ε ∘ e.symm) (W.action (LieSubalgebra.inclusion hn X) v) = 0 := by
  intro e W
  let F₀ : Z.V →ₗ[ℂ] ℂ := R.lowestCoefficient (ε ∘ e.symm)
  let D : (N).parabolicData.parabolic →ₗ⁅ℂ⁆ Module.End ℂ Z.V := W.action
  let f : (N).parabolicData.parabolic →ₗ[ℂ] ℂ := F₀.comp (D.toLinearMap.flip v)
  refine positive_vanishing_of_root_spaces (G).cartan H₀ (N).parabolicData.parabolic hn f ?_ X
  intro β hβ Y hY
  have hcase := (hsign β).mp hβ
  rcases hcase with h₁ | ⟨h₀, h₂⟩
  · have hz : D Y v = 0 :=
      centralOrdinary_normalizedCoefficient_strictRoot hs hpos η hη hlen hform J
        (Z := Z) ν β h₁ Y hY v
    exact (congrArg F₀ hz).trans (map_zero F₀)
  · exact centralOrdinary_normalizedLowestCoefficient_leviRoot hs hpos η hη hlen hform
      J R ε ν β h₀ h₂ Y hY v

/-- The enveloping translates of the oriented lowest coefficients
separate vectors after normalized inflation. The two scalar
characters preserve the invariant subspace on which all translates
of the coefficients vanish. -/
theorem centralOrdinary_normalizedLowestCoefficients_separate
    (ν : Module.Dual ℂ (G).splitSpace) (v : Z.V) :
    let e : Fin s ≃ I := centralLinearLeviPlaneEquiv s hs hpos hlen
    let W : PairModule.{0} ((N).parabolicData.parabolicPair) :=
      pairCharacterTwist (J.data.outerSplit.character ν) ((N).inflationFunctor.obj Z)
    (∀ (ε : Fin s → Bool) (u : UniversalEnvelopingAlgebra ℂ (N).parabolicData.parabolic),
      R.lowestCoefficient (ε ∘ e.symm) (UniversalEnvelopingAlgebra.lift ℂ W.action u v) = 0) →
      v = 0 := by
  exact separate_normalized_action (N) Z (J.data.outerSplit.character ν)
    (LieSubalgebra.inclusion J.levi_le_outer) J.outer_retraction R
    (fun q a ↦ LinearLeviCoordinates.exists_isolated_plane (F) (C) q a)
    (centralLinearLeviPlaneEquiv s hs hpos hlen) v

end ClassicalFPP.SectionFour
