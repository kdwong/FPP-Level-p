import ClassicalFPP.SectionFourProposition45PlaneInputs
import ClassicalFPP.SectionFourProposition45QuotientTransport
import ClassicalFPP.SectionFourProposition45Auxiliary
import ClassicalFPP.SectionFourProposition45PlaneMap
import ClassicalFPP.SectionFourProposition45PlaneHaar
import ClassicalFPP.SectionFourProposition45WallDegree
import ClassicalFPP.SectionFourProposition45OppositeRay
import ClassicalFPP.SectionFourOrdinaryHaarPairing
import ClassicalFPP.SectionFourZeroSignFlagStages
import ClassicalFPP.SectionFourCentralDualSplitFlag

/-! The moving sign deformation in the presence of discrete planes. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open Representation UniversalEnvelopingAlgebra
open MeasureTheory
open AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped TensorProduct ComplexConjugate MonoidAlgebra InnerProductSpace

set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

open scoped MovingSignInstances

local notation "v₀" => signDeformationOrigin

attribute [local instance 100] LieRing.ofAssociativeRing

set_option cleanup.letToHave false
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

/-- Evaluation on a summand included via an induction-in-stages isomorphism. -/
private theorem planeRay_stage_evaluation
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : AlgebraicPair A g} {Q : AlgebraicPair B l}
    (N : OrdinaryInduction.NormalizedData P Q)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    {W V : PairModule.{0} Q} {X : PairModule.{0} P}
    (f : W ⟶ V) (E : X ≅ (N.parameterFunctor χ hP).obj V)
    (a : (N.parameterFunctor χ hP).obj W ⟶ X)
    (ha : a = (N.parameterFunctor χ hP).map f ≫ E.inv)
    {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (e : V.V →ₗ[ℂ] Z) (p : X.V →ₗ[ℂ] Z)
    (he : (e.comp (N.parameterEvaluation hP χ V)).comp (PairModule.linearMap E.hom) = p)
    (u : ((N.parameterFunctor χ hP).obj W).V) :
    p (PairModule.linearMap a u) = e (PairModule.linearMap f (N.parameterEvaluation hP χ W u)) := by
  subst a
  let z := PairModule.linearMap ((N.parameterFunctor χ hP).map f) u
  have hinv : PairModule.linearMap E.hom (PairModule.linearMap E.inv z) = z :=
    LinearMap.congr_fun (congrArg PairModule.linearMap E.inv_hom_id) z
  exact (LinearMap.congr_fun he (PairModule.linearMap E.inv z)).symm.trans
    ((congrArg (e.comp (N.parameterEvaluation hP χ V)) hinv).trans
      (congrArg e (LinearMap.congr_fun (N.parameterEvaluation_map hP χ W f) u)))

/-- Compatibility of evaluation determines the compact intertwiner. -/
private theorem planeRay_compact_square
    {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : AlgebraicPair A g} {W₀ W X₀ X : PairModule.{0} P}
    (a₀ : W₀ ⟶ X₀) (a : W ⟶ X)
    {Z V : Type} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
    (p₀ : X₀.V →ₗ[ℂ] Z) (p : X.V →ₗ[ℂ] Z)
    (q₀ : W₀.V →ₗ[ℂ] V) (q : W.V →ₗ[ℂ] V) (e : V →ₗ[ℂ] Z) :
    letI := W₀.coaction
    letI := W.coaction
    letI := X₀.coaction
    letI := X.coaction
    ∀ (d : TauCeti.Comodule.Hom ℂ A W₀.V W.V) (j : TauCeti.Comodule.Hom ℂ A X.V X₀.V),
      (∀ f g : TauCeti.Comodule.Hom ℂ A W₀.V X₀.V, (∀ u, p₀ (f u) = p₀ (g u)) → f = g) →
      (∀ x, p₀ (j x) = p x) → (∀ u, q (d u) = q₀ u) →
      (∀ u, p (PairModule.linearMap a u) = e (q u)) →
      (∀ u, p₀ (PairModule.linearMap a₀ u) = e (q₀ u)) →
      ∀ u, j (PairModule.linearMap a (d u)) = PairModule.linearMap a₀ u := by
  letI := W₀.coaction
  letI := W.coaction
  letI := X₀.coaction
  letI := X.coaction
  intro d j cancel hj hd ha ha₀ u
  let i := PairModule.toComoduleHom (PairModule.morphism_intertwines a)
  let i₀ := PairModule.toComoduleHom (PairModule.morphism_intertwines a₀)
  have h := cancel (TauCeti.Comodule.Hom.comp j (TauCeti.Comodule.Hom.comp i d)) i₀
    (fun x ↦ (hj (PairModule.linearMap a (d x))).trans
      ((ha (d x)).trans ((congrArg e (hd x)).trans (ha₀ x).symm)))
  exact DFunLike.congr_fun h u

private abbrev planeRay_frameFibre
    {B C g l : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    (P : AlgebraicPair B g) (Q : AlgebraicPair C l) (φ : B →ₐc[ℂ] C) (j : l →ₗ⁅ℂ⁆ g)
    (hi : ∀ D : AlgebraicGroupLieAlgebra ℂ C, j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ D))
    (ha : ∀ (k : C →ₐ[ℂ] ℂ) (y : l),
      j (atPoint k Q.adjoint y) = atPoint (k.comp φ.toAlgHom) P.adjoint (j y))
    (hC : AlgebraicPointsSeparate C) (X : PairModule.{0} P) :
    X.V ≃ₗ[ℂ] (pairCoordinateTransport P Q φ j hi ha hC X).V :=
  LinearEquiv.refl ℂ X.V

/-- Evaluation of the compact action after a change of Levi coordinates. -/
private theorem planeRay_frame_atPoint
    {B C g l : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    (P : AlgebraicPair B g) (Q : AlgebraicPair C l) (φ : B →ₐc[ℂ] C) (j : l →ₗ⁅ℂ⁆ g)
    (hi : ∀ D : AlgebraicGroupLieAlgebra ℂ C, j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ D))
    (ha : ∀ (k : C →ₐ[ℂ] ℂ) (y : l),
      j (atPoint k Q.adjoint y) = atPoint (k.comp φ.toAlgHom) P.adjoint (j y))
    (hC : AlgebraicPointsSeparate C) (X : PairModule.{0} P)
    (k : C →ₐ[ℂ] ℂ) (z : X.V) :
    planeRay_frameFibre P Q φ j hi ha hC X (atPoint (k.comp φ.toAlgHom) X.coaction z) =
      atPoint k (pairCoordinateTransport P Q φ j hi ha hC X).coaction
        (planeRay_frameFibre P Q φ j hi ha hC X z) :=
  (pairCoordinate_corestrict_atPoint φ X.coaction k z).symm

/-- Pull the evaluation identity through the chosen identification of the
coefficient spaces. The points on the two compact groups correspond under the
contravariant map on coordinate algebras. -/
private theorem planeRay_pullback_evaluation
    {A V W I : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (U : V ≃ₗ[ℂ] W) (F : A →ₗ[ℂ] W)
    (a b z : A) (S : I → V →ₗ[ℂ] V) (T : W →ₗ[ℂ] W) (i j : I)
    (hab : a = b) (hij : i = j) (hF : F a = T (F z))
    (hU : ∀ v, U (S i v) = T (U v)) :
    U.symm (F b) = S j (U.symm (F z)) := by
  subst b
  subst j
  apply U.injective
  rw [hU, U.apply_symm_apply, U.apply_symm_apply, hF]

private theorem planeRay_injective_fibre_zero
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (U : V ≃ₗ[ℂ] W) (z : W) (h : U.symm z = 0) : z = 0 :=
  U.symm.injective (h.trans (map_zero U.symm).symm)

private theorem planeRay_compose_point
    {V W T I : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup T] [Module ℂ T] (F : V ≃ₗ[ℂ] W) (G : W ≃ₗ[ℂ] T)
    (a : I → V →ₗ[ℂ] V) (b : W →ₗ[ℂ] W) (c : T →ₗ[ℂ] T)
    (i j : I) (hij : i = j) (hf : ∀ v, F (a i v) = b (F v))
    (hg : ∀ w, G (b w) = c (G w)) (v : V) :
    F.trans G (a j v) = c (F.trans G v) := by
  subst j
  exact (congrArg G (hf v)).trans (hg (F v))

section Planes

variable {m s j b : ℕ} (hs : 2 * s ≤ m + 1) (hp : 0 < s)
  (η : Fin (m + 1) → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = m + 1)
  (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "r" => m + 1
local notation "G" => centralOriginalCartanGeometry s hs hp η hη hlen hform
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "L" => centralOrdinaryLineIndices (n := r) s
local notation "P₀" => originalSymplecticCartanPair r
local notation "I₀" => centralOriginalInductionGeometry s hs hp η hη hlen hform
local notation "Fib" => fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q}
local notation "coords" => centralLinearLeviCoordinates s hs hp η hη hlen hform
local notation "Pℓ" => centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform

attribute [local instance] CategoryTheory.Hom.group

private def planeRay_lieEquivOfEq {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {p q : LieSubalgebra ℂ g} (h : p = q) : p ≃ₗ⁅ℂ⁆ q :=
  LieEquiv.ofEq p q (congrArg (fun a : LieSubalgebra ℂ g ↦ (a : Set g)) h)

/-- At a collision of two ordinary lines each absolute block has at most
two axes.  All other blocks are single fibres of the split-axis map. -/
private theorem planeRay_twoLine_separating
    (c : Fin (r - s) → ℝ) (a₀ b₀ : Fin (r - s))
    (ha₀ : s ≤ a₀.val) (hb₀ : s ≤ b₀.val)
    (hblocks : ∀ i j, |c i| = |c j| ↔ i = j ∨ (i = a₀ ∧ j = b₀) ∨ (i = b₀ ∧ j = a₀)) :
    AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate
      ((centralSplitFunctionEquiv s hs).symm c).val) := by
  classical
  let wall := ((centralSplitFunctionEquiv s hs).symm c).val
  apply splitCompactAlgebraicPointsSeparate_of_small_absolute_blocks
  intro t _
  let U := {a : Fin r // |wall a| = t}
  let f := centralSplitAxis s hs
  have hrow (a : Fin r) : wall a = c (f a) := rfl
  have habs (a b : U) : f a.val = f b.val ∨
      (f a.val = a₀ ∧ f b.val = b₀) ∨ (f a.val = b₀ ∧ f b.val = a₀) := by
    apply (hblocks (f a.val) (f b.val)).mp
    rw [← hrow, ← hrow, a.property, b.property]
  have hSingleA {a b : Fin r} (ha : f a = a₀) (hb : f b = a₀) : a = b := by
    letI : Subsingleton {k : Fin r // f k = a₀} :=
      Fintype.card_le_one_iff_subsingleton.mp (by
        rw [centralSplitAxis_fiber_card s hs, if_neg (not_lt_of_ge ha₀)])
    exact congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : {k // f k = a₀}) ⟨b, hb⟩)
  have hSingleB {a b : Fin r} (ha : f a = b₀) (hb : f b = b₀) : a = b := by
    letI : Subsingleton {k : Fin r // f k = b₀} :=
      Fintype.card_le_one_iff_subsingleton.mp (by
        rw [centralSplitAxis_fiber_card s hs, if_neg (not_lt_of_ge hb₀)])
    exact congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : {k // f k = b₀}) ⟨b, hb⟩)
  change Nat.card U ≤ 2
  rw [Nat.card_eq_fintype_card]
  by_cases h : ∃ a b : U, f a.val ≠ f b.val
  · obtain ⟨a, b, hne⟩ := h
    have ha : f a.val = a₀ ∨ f a.val = b₀ :=
      ((habs a b).resolve_left hne).imp And.left And.left
    have hall (l : U) : f l.val = a₀ ∨ f l.val = b₀ := by
      rcases habs l a with h | h | h
      · exact h.symm ▸ ha
      · exact Or.inl h.1
      · exact Or.inr h.1
    have hmap : Function.Injective (fun a : U ↦ decide (f a.val = a₀)) := by
      intro a b h
      by_cases hfirst : f a.val = a₀
      · have hsecond : f b.val = a₀ := by simpa [hfirst] using h.symm
        exact Subtype.ext (hSingleA hfirst hsecond)
      · have hsecond : f b.val ≠ a₀ := by simpa [hfirst] using h.symm
        exact Subtype.ext (hSingleB ((hall a).resolve_left hfirst) ((hall b).resolve_left hsecond))
    simpa only [Fintype.card_bool] using Fintype.card_le_of_injective _ hmap
  · push Not at h
    by_cases hU : Nonempty U
    · obtain ⟨a⟩ := hU
      let g (b : U) : {k : Fin r // f k = f a.val} := ⟨b.val, h b a⟩
      have hg : Function.Injective g := fun b d he ↦
        Subtype.ext (congrArg (fun z : {k : Fin r // f k = f a.val} ↦ z.val) he)
      have hb := Fintype.card_le_of_injective g hg
      rw [centralSplitAxis_fiber_card s hs] at hb
      split_ifs at hb <;> omega
    · letI : IsEmpty U := not_nonempty_iff.mp hU
      simp

private theorem planeRay_inverse_conjugacy {W : Type*} [Group W] {k x y : W}
    (h : k * x = y * k) : k⁻¹ * y = x * k⁻¹ := by
  apply mul_right_cancel (b := k)
  simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using
    congrArg (fun g ↦ k⁻¹ * g) h.symm

set_option allowUnsafeReducibility true in
attribute [local reducible] originalNativeCompactWeightData
set_option maxHeartbeats 15000000 in
private theorem moving_sign_planes_conclusion_for_quotient
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (hJ : (I₀).SameCompactRestrictions J) (Z : PairModule.{0} J.leviPair)
    (S : Finset L) (hS : S.card = j)
    (Z₀ : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (Pℓ) (coords))
      (coords).compact (centralOrdinarySubsetSign s hs S))
    (ν : Module.Dual ℂ (G).splitSpace) (hν : J.IsDominant ν)
    (hreal : ∀ (X : (G).splitSpace) (X₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
      X.val.val = (1 : ℂ) ⊗ₜ[ℝ] X₀ → (ν X).im = 0)
    {Y : PairModule.{0} (P₀).algebraicPair}
    (hY : Y.IsIrreducible)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hδLowest : (originalNativeCompactWeightData r).IsLowest Y.coaction δ)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h)
    (hfixed : ∀ i : L,
      0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val ∧
      (centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val ≤ ℓ ∨
        h ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val))
    (hplanes : ∀ i : Fin (r - s), i.val < s →
      0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i ∧
        centralOrdinaryFactorExponent hs hp η hη hlen hform ν i ≤ ℓ)
    (hmoving : ∃ i ∈ centralSignRayLines hs hp η hη hlen hform ν h, i ∈ S) 
    (q₀ : centralSignOrdinaryRay hs hp η hη hlen hform J Z ν h 0 ⟶ Y)
    (hq₀ : Function.Surjective (PairModule.linearMap q₀)) :
      MovingSignRayConclusion
        (fun v ↦ centralSignOrdinaryRay hs hp η hη hlen hform J Z ν h v.val)
        (fun v ↦ centralSignOppositeOrdinaryRay hs hp η hη hlen hform J Z ν h v.val)
        Y q₀ δ τ := by
  classical
  have hcut : ℓ < h := (lt_add_of_pos_right ℓ zero_lt_one).trans hgap
  have hcutPos : 0 < h := hℓ.trans_lt hcut
  have hδY := hδLowest.1
  let S_pos := fun v : SignDeformationRay ↦ centralSignOrdinaryRay hs hp η hη hlen hform J Z ν h v.val
  let S_neg := fun v : SignDeformationRay ↦ centralSignOppositeOrdinaryRay hs hp η hη hlen hform J Z ν h v.val
  let claim := MovingSignRayConclusion S_pos S_neg Y q₀ δ τ
  suffices claim from this
  have hn (i : Fin (r - s)) : 0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i := by
    by_cases hi : i.val < s
    · exact (hplanes i hi).1
    · exact (hfixed ⟨i, Nat.le_of_not_gt hi⟩).1
  have hg (i : Fin (r - s)) : centralOrdinaryFactorExponent hs hp η hη hlen hform ν i ≤ ℓ ∨
      h ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i := by
    by_cases hi : i.val < s
    · exact Or.inl (hplanes i hi).2
    · exact (hfixed ⟨i, Nat.le_of_not_gt hi⟩).2
  have hpCut (i : Fin (r - s)) (hi : i.val < s) :
      centralOrdinaryFactorExponent hs hp η hη hlen hform ν i < h :=
    (hplanes i hi).2.trans_lt hcut
  have horder (v : SignDeformationRay) := centralOrdinary_signed_order_along_moving_ray
    hs hp η hη hlen hform J ν h v.val hcutPos v.property hn hpCut
  have hSplitGrading := centralOrdinaryGrading_exists_realSplit hs hp η hη hlen hform J
  obtain ⟨x, hx⟩ := hSplitGrading
  have hNested := centralOrdinaryGrading_refines_moving_of_plane_bound
    hs hp η hη hlen hform J ν hν x hx h hcutPos hn hpCut
  let M := centralSignRayLines hs hp η hη hlen hform ν h
  let dM := centralMovingLineSplitFunctions hs M
  let y := centralMovingIntermediateSplit hs x M
  have hProj := centralOrdinaryLeviProjection_matrix hs hp η hη hlen hform J x hx
  have hParamParabolic := centralOrdinaryParabolic_eq_splitFlag hs hp η hη hlen hform J x hx
  have hRootCross := centralMovingIntermediate_crossings hs x M hNested
  have hLowerCoaction := exists_symplecticNativeLowerCoaction
    (originalNativeSymplecticMatrixCoordinates r) (originalNativeCompactWeightData r)
    (compactCoordinateAlgebraicPointsSeparate r)
  obtain ⟨d, hdF, hd⟩ := hLowerCoaction
  have hFibreDetection := centralSign_deformationDetection_of_prescribed_fibre
    hs hp η hη hlen hform J hJ Z S hS Z₀ δ τ hδ hτ d hd
  obtain ⟨hm, hdetect⟩ := hFibreDetection
  have hD4 := hdetect _ hmoving
  have hm₀ : letI := δ.action; letI := (S_pos v₀).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
        (Fin δ.dim → ℂ) (S_pos v₀).V) = 1 := by
    exact hm (ν + ((signDeformationOrigin).val : ℂ) • centralMovingLineDirection hs hp η hη hlen hform M)
  let block := centralSplitFunctionEquiv s hs
  let axis : Fin r ⊕ Fin r → Fin (r - s) ⊕ Fin (r - s) :=
    Sum.map (centralSplitAxis s hs) (centralSplitAxis s hs)
  let wₓ := OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin r)
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin (r - s))
  have hAxis : Function.Surjective axis := by
    have hrep (i : Fin (r - s)) : centralSplitAxis s hs (centralSplitAxisRepresentative s i) = i :=
      (centralSplitAxis_eq_iff s hs i _).mpr (Or.inl rfl)
    intro i
    cases i with
    | inl i => exact ⟨.inl (centralSplitAxisRepresentative s i), congrArg Sum.inl (hrep i)⟩
    | inr i => exact ⟨.inr (centralSplitAxisRepresentative s i), congrArg Sum.inr (hrep i)⟩
  have hLift (a : centralSplitFunctions s hs) (i : Fin r ⊕ Fin r) :
      w (block a) (axis i) = wₓ a.val i := by
    have h := congrArg Subtype.val (block.symm_apply_apply a)
    cases i with
    | inl i => exact congrFun h i
    | inr i => exact congrArg Neg.neg (congrFun h i)
  have hLiftBlock (a : Fin (r - s) → ℝ) (i : Fin r ⊕ Fin r) :
      w a (axis i) = wₓ (block.symm a).val i := by
    cases i <;> rfl
  have hLiftOrder (a : Fin (r - s) → ℝ) (p q : Fin r ⊕ Fin r) :
      w a (axis p) < w a (axis q) ↔ wₓ (block.symm a).val p < wₓ (block.symm a).val q := by
    rw [hLiftBlock a p, hLiftBlock a q]
  have hxB : Function.Injective (w (block x)) := by
    intro i k hik
    obtain ⟨p, rfl⟩ := hAxis i
    obtain ⟨q, rfl⟩ := hAxis k
    rw [hLift, hLift] at hik
    have h := (centralOrdinaryGrading_signed_eq_iff hs hp η hη hlen hform J x hx p q).mp hik
    cases p <;> cases q <;> simpa [axis, centralRegularSplitSameBlock] using h
  have hyB : Function.Injective (w (block y)) := by
    intro i k hik
    obtain ⟨p, rfl⟩ := hAxis i
    obtain ⟨q, rfl⟩ := hAxis k
    rw [hLift, hLift] at hik
    apply hxB
    rw [hLift, hLift]
    exact (centralMovingIntermediate_signed_eq hs x M hNested p q).mp hik
  have hNeg (a : Fin (r - s) → ℝ) (i : Fin (r - s) ⊕ Fin (r - s)) : w (-a) i = -w a i := by
    cases i <;> rfl
  have hxOpp : Function.Injective (w (-block x)) := by
    intro p q h
    rw [hNeg, hNeg] at h
    exact hxB (neg_injective h)
  have hSingleChoice :=
    exists_fineSplitFlag_endpoint_with_single_wall (block y) (-block x) hyB hxOpp
  obtain ⟨xOpp, hOppOrder, hSingleWall⟩ := hSingleChoice
  have hOpp : Function.Injective (w xOpp) :=
    signedFlag_injective_of_same_order hxOpp (fun p q ↦ (hOppOrder p q).symm)
  have hOrderedChoice := signedFlagWall_ordered_parameters (block y) xOpp
  obtain ⟨l, times, ht⟩ := hOrderedChoice
  have hChamberChoice :=
    signedFlagWall_chambers (block y) xOpp hyB hOpp times ht
  obtain ⟨chamber, hChamber, hStart, hEnd, hWall⟩ := hChamberChoice
  let Flag := {a : Fin (r - s) → ℝ // Function.Injective (w a)}
  let first : Flag := ⟨block x, hxB⟩
  let path (i : Fin (l + 1)) : Flag :=
    ⟨(1 - chamber i) • block y + chamber i • xOpp, (hChamber i).2⟩
  let row (t : ℝ) := (1 - t) • block y + t • xOpp
  have hWallGrade (i : Fin l) (p q : Fin r ⊕ Fin r)
      (hpq : w (path i.castSucc).val (axis p) < w (path i.castSucc).val (axis q))
      (he : w (row (times i)) (axis p) = w (row (times i)) (axis q)) :
      wₓ dM.val p < wₓ dM.val q ∧
      w (path i.succ).val (axis q) < w (path i.succ).val (axis p) := by
    have ht' := ((ht (times i)).mp ⟨i, rfl⟩).1
    have hy := (signedFlagWall_order_on_both_sides (block y) xOpp (axis p) (axis q) ht'
      (hWall i).1 (hWall i).2.1 he).1.mp hpq
    have hrev : 1 - times i ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht'.2, sub_lt_self _ ht'.1⟩
    have he' : w ((1 - (1 - times i)) • xOpp + (1 - times i) • block y) (axis q) =
        w ((1 - (1 - times i)) • xOpp + (1 - times i) • block y) (axis p) := by
      rw [show 1 - (1 - times i) = times i by ring, add_comm]
      exact he.symm
    have hOpp' := signedFlagWall_crossing_oriented xOpp (block y) (axis q) (axis p)
      (1 - times i) hrev hy he'
    have hr := (signedFlagWall_order_on_both_sides (block y) xOpp (axis q) (axis p) ht'
      (hWall i).1 (hWall i).2.1 he.symm).2.mpr hOpp'
    have hx' := (hOppOrder (axis q) (axis p)).mp hOpp'
    change w (-block x) (axis q) < w (-block x) (axis p) at hx'
    change w (block y) (axis p) < w (block y) (axis q) at hy
    rw [hNeg, hNeg, neg_lt_neg_iff, hLift, hLift] at hx'
    rw [hLift, hLift] at hy
    exact ⟨((hRootCross p q hx').2).mp hy, hr⟩
  let grading (c : Flag) := (block.symm c.val).val
  have hSameBlocks (c : Flag) (p q : Fin r ⊕ Fin r) :
      wₓ x.val p = wₓ x.val q ↔ wₓ (grading c) p = wₓ (grading c) q := by
    rw [← hLift x p, ← hLift x q, ← hLiftBlock c.val p, ← hLiftBlock c.val q]
    exact hxB.eq_iff.trans c.property.eq_iff.symm
  choose compactTransport hCompactTransport using fun c : Flag ↦
    exists_lemma47SplitCompactEquiv_of_same_blocks x.val (grading c) (hSameBlocks c)
  have hOrdinaryRestriction : J.data.outer.parabolicData.compact.coordinate =
      centralOriginalOrdinaryComplexRestriction s hs := hJ.2.2.1
  let rayParameter (v : SignDeformationRay) := ν + (v.val : ℂ) • centralMovingLineDirection hs hp η hη hlen hform M
  have hParameterReal (v : SignDeformationRay) (q : Fin (r - s)) :
      (centralSignSplitCoordinate hs hp η hη hlen hform (rayParameter v) q).im = 0 := by
    let d := block.symm (Pi.single q (1 : ℝ))
    have hνq : (centralSignSplitCoordinate hs hp η hη hlen hform ν q).im = 0 :=
      hreal _ (centralRealSplitLinear s hs d) rfl
    unfold rayParameter
    rw [centralSignSplitCoordinate_add_movingLineDirection, Complex.add_im, hνq, zero_add]
    split <;> simp
  let u (v : SignDeformationRay) (i : Fin (r - s)) :=
    centralOrdinaryFactorExponent hs hp η hη hlen hform (rayParameter v) i
  let φ (v : SignDeformationRay) (c : Flag) (t : ℝ) : ℂ :=
    if h : ∃ i, w c.val i = t then (w (u v) (Classical.choose h) : ℂ) else 0
  have hφ (v : SignDeformationRay) (c : Flag) (i : Fin (r - s) ⊕ Fin (r - s)) :
      φ v c (w c.val i) = (w (u v) i : ℂ) := by
    let h : ∃ j, w c.val j = w c.val i := ⟨i, rfl⟩
    unfold φ
    rw [dif_pos h, c.property (Classical.choose_spec h)]
  have hφOdd (v : SignDeformationRay) (c : Flag) (t : ℝ) : φ v c (-t) = -φ v c t := by
    let opp (i : Fin (r - s) ⊕ Fin (r - s)) := i.swap
    have hOppWeight (a : Fin (r - s) → ℝ) (i : Fin (r - s) ⊕ Fin (r - s)) :
        w a (opp i) = -w a i := by
      cases i <;> simp [w, opp, OrdinaryInduction.splitDiagonalWeights]
    by_cases h : ∃ i, w c.val i = t
    · obtain ⟨i, rfl⟩ := h
      rw [← hOppWeight, hφ, hφ, hOppWeight, Complex.ofReal_neg]
    · have h' : ¬ ∃ i, w c.val i = -t := by
        rintro ⟨i, hi⟩
        exact h ⟨opp i, by rw [hOppWeight, hi, neg_neg]⟩
      simp only [φ, dif_neg h, dif_neg h', neg_zero]
  have hφAxis (v : SignDeformationRay) (c : Flag) (i : Fin r) :
      φ v c (grading c i) = (u v (centralSplitAxis s hs i) : ℂ) :=
    hφ v c (.inl (centralSplitAxis s hs i))
  have hCharacter (v : SignDeformationRay) (c : Flag) (X : lemma47OriginalSplitParabolicLie r (grading c)) :
      (zeroPrincipalStageParameter (grading c) (φ v c)).differential X =
        ∑ i : Fin r, (u v (centralSplitAxis s hs i) : ℂ) *
          (symplecticComplexification (I := Fin r) X.val).val (.inl i) (.inl i) := by
    rw [zeroPrincipalStageParameter_differential (grading c) (φ v c) (hφOdd v c)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hφAxis v c i]
  let F (v : SignDeformationRay) (c : Flag) := lemma47AssociatedParabolicInduction x.val (grading c)
    (hSameBlocks c) (compactTransport c).toBialgHom (hCompactTransport c)
    (zeroPrincipalStageParameter (grading c) (φ v c))
  have hFirstGrading : grading first = x.val :=
    congrArg Subtype.val (block.symm_apply_apply x)
  have hLastGrading (p q : Fin r ⊕ Fin r) :
      wₓ (grading (path (Fin.last l))) p < wₓ (grading (path (Fin.last l))) q ↔
      wₓ (-x).val p < wₓ (-x).val q := by
    rw [← hLiftOrder (path (Fin.last l)).val p q,
      ← hLift (-x) p, ← hLift (-x) q, map_neg]
    exact (hEnd (axis p) (axis q)).trans (hOppOrder (axis p) (axis q))
  let origOpp := nonnegativeAdjointSubalgebra (-J.ordinaryGrading.val)
  have hOppD : origOpp =
      (lemma47SplitParabolicMatrixLie (S := ℂ) (grading (path (Fin.last l)))).comap
        (centralRealSplitCoordinates s hs).toLieHom := by
    have hFlag : lemma47SplitParabolicMatrixLie (S := ℂ) (grading (path (Fin.last l))) =
        lemma47SplitParabolicMatrixLie (S := ℂ) (-x).val := le_antisymm
      (lemma47SplitParabolic_le_of_signed_order (grading (path (Fin.last l))) (-x).val
        (fun p q h ↦ (hLastGrading p q).mpr h))
      (lemma47SplitParabolic_le_of_signed_order (-x).val (grading (path (Fin.last l)))
        (fun p q h ↦ (hLastGrading p q).mp h))
    rw [hFlag, centralSplitParabolic_eq_nonnegativeAdjoint hs (-x)]
    simp only [origOpp, hx, map_neg, TensorProduct.tmul_neg]
  have hStartD : (lemma47SplitParabolicMatrixLie (S := ℂ) (grading first)).comap
      (centralRealSplitCoordinates s hs).toLieHom = J.data.outer.parabolicData.parabolic := by
    rw [hFirstGrading]
    exact hParamParabolic.symm
  let pStart : lemma47OriginalSplitParabolicLie r (grading first) ≃ₗ⁅ℂ⁆
      J.data.outer.parabolicData.parabolic := (centralOrdinaryFrameParabolicEquiv hs (grading first)).trans
    (planeRay_lieEquivOfEq hStartD)
  let pEnd : lemma47OriginalSplitParabolicLie r (grading (path (Fin.last l))) ≃ₗ⁅ℂ⁆ origOpp :=
    (centralOrdinaryFrameParabolicEquiv hs (grading (path (Fin.last l)))).trans
    (planeRay_lieEquivOfEq hOppD.symm)
  have hpStart (X : lemma47OriginalSplitParabolicLie r (grading first)) :
      (pStart X).val = atPoint (centralOrdinaryFramePoint hs).ofConv (P₀).adjoint X.val :=
    centralOrdinaryFrameParabolicEquiv_val hs (grading first) X
  have hpEnd (X : lemma47OriginalSplitParabolicLie r (grading (path (Fin.last l)))) :
      (pEnd X).val = atPoint (centralOrdinaryFramePoint hs).ofConv (P₀).adjoint X.val :=
    centralOrdinaryFrameParabolicEquiv_val hs (grading (path (Fin.last l))) X
  have hFrameDifferential (v : SignDeformationRay) (c : Flag)
      (X : lemma47OriginalSplitParabolicLie r (grading c)) :
      rayParameter v (J.splitProjection (atPoint (centralOrdinaryFramePoint hs).ofConv (P₀).adjoint X.val)) =
        (zeroPrincipalStageParameter (grading c) (φ v c)).differential X := by
    rw [centralOrdinarySplitParameter_eq_exponent_trace hs hp η hη hlen hform J (rayParameter v) (hParameterReal v),
      centralOrdinaryFramePoint_adjoint, hCharacter v c X] <;> rfl
  have hStartDifferential (v : SignDeformationRay) (X : lemma47OriginalSplitParabolicLie r (grading first)) :
      (J.data.outerSplit.character (rayParameter v)).differential (pStart X) =
        (zeroPrincipalStageParameter (grading first) (φ v first)).differential X := by
    rw [J.data.outerSplit.differential, J.outer_split, hpStart]
    exact hFrameDifferential v first X
  have hParameterCartan (v : SignDeformationRay) (X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :
      rayParameter v (J.splitProjection (complexificationLieEquiv (P₀).theta X)) = -rayParameter v (J.splitProjection X) := by
    rw [centralOrdinarySplitParameter_eq_exponent_trace hs hp η hη hlen hform J (rayParameter v) (hParameterReal v),
      centralOrdinarySplitParameter_eq_exponent_trace hs hp η hη hlen hform J (rayParameter v) (hParameterReal v),
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [centralOrdinaryFrame_cartan_matrix hs, Matrix.neg_apply, Matrix.transpose_apply, mul_neg]
  have hEndDifferential (v : SignDeformationRay) (X : lemma47OriginalSplitParabolicLie r (grading (path (Fin.last l)))) :
      (centralSignOppositeCharacter hs hp η hη hlen hform J (rayParameter v)).differential (pEnd X) =
        (zeroPrincipalStageParameter (grading (path (Fin.last l))) (φ v (path (Fin.last l)))).differential X := by
    have hd := centralSignOppositeCharacter_differential hs hp η hη hlen hform J
      (rayParameter v) (pEnd X)
    exact hd.trans ((congrArg (fun z : ℂ ↦ -z) (hParameterCartan v (pEnd X).val)).trans
      ((neg_neg _).trans ((congrArg (fun Y ↦ rayParameter v (J.splitProjection Y)) (hpEnd X)).trans
        (hFrameDifferential v (path (Fin.last l)) X))))
  let eOpp (v : SignDeformationRay) :=
    centralSignOppositeParabolicRay_iso hs hp η hη hlen hform J Z ν h v.val
  have hCompactFrame := exists_centralOrdinaryFrameCompactEquiv hs x.val
    (centralOrdinaryGrading_signed_eq_iff hs hp η hη hlen hform J x hx)
  obtain ⟨eFrame, heFrame⟩ := hCompactFrame
  let k := centralOrdinaryFramePoint hs
  let pₓ : lemma47OriginalSplitParabolicLie r x.val ≃ₗ⁅ℂ⁆ J.data.outer.parabolicData.parabolic :=
    (centralOrdinaryFrameParabolicEquiv hs x.val).trans
      (planeRay_lieEquivOfEq hParamParabolic.symm)
  have hpₓ (X : lemma47OriginalSplitParabolicLie r x.val) :
      (pₓ X).val = atPoint k.ofConv (P₀).adjoint X.val :=
    centralOrdinaryFrameParabolicEquiv_val hs x.val X
  let pL := LieSubalgebra.inclusion (lemma47OriginalSplitLevi_le_parabolic r x.val)
  let jₓ := J.data.outer.parabolicData.projection.comp (pₓ.toLieHom.comp pL)
  have hjₓ (X : lemma47OriginalSplitLeviLie r x.val) :
      (jₓ X).val = atPoint k.ofConv (P₀).adjoint X.val := by
    apply (centralRealSplitCoordinates s hs).injective
    refine Eq.trans ?_ (centralOrdinaryFramePoint_adjoint hs X.val).symm
    apply Subtype.ext
    ext i j
    change (centralRealSplitCoordinates s hs
      (J.data.outer.parabolicData.projection (pₓ (pL X))).val).val i j = _
    rw [hProj, hpₓ, centralOrdinaryFramePoint_adjoint hs (pL X).val]
    split_ifs with hij
    · rfl
    · exact ((mem_lemma47SplitLeviMatrixLie x.val
        (symplecticComplexification (I := Fin r) X.val)).mp X.property i j hij).symm
  have hjInjective : Function.Injective jₓ := by
    intro X Y h
    have h' := (hjₓ X).symm.trans ((congrArg Subtype.val h).trans (hjₓ Y))
    have h'' := (centralOrdinaryFramePoint_adjoint hs X.val).symm.trans
      ((congrArg (centralRealSplitCoordinates s hs) h').trans (centralOrdinaryFramePoint_adjoint hs Y.val))
    exact Subtype.ext ((symplecticComplexification (I := Fin r)).injective h'')
  let Bₓ := ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x.val
  let rₓ := lemma47SplitCompactComplexRestriction x.val
  let r₀ := J.data.outer.parabolicData.compact.coordinate
  let Qₓ := lemma47SplitLeviPair x.val
  have hO : AlgebraicPointsSeparate O := by
    intro a b hab
    exact centralOrdinaryCompactRealPoints_separating s hs a b (fun q ↦ hab (complexPoint _ q))
  have hBₓ : AlgebraicPointsSeparate Bₓ := by
    intro a b hab
    apply eFrame.symm.injective
    apply hO
    intro q
    exact hab (q.comp eFrame.symm.toAlgEquiv.toAlgHom)
  have hConj (q : Bₓ →ₐ[ℂ] ℂ) : k * WithConv.toConv (q.comp rₓ.toAlgHom) =
      WithConv.toConv ((q.comp eFrame.toAlgEquiv.toAlgHom).comp r₀.toAlgHom) * k := by
    simpa only [r₀, hOrdinaryRestriction] using heFrame q
  have hiₓ (D : AlgebraicGroupLieAlgebra ℂ Bₓ) :
      jₓ (Qₓ.inclusion D) = J.leviPair.inclusion (coordinateTangentMap eFrame.toBialgHom D) := by
    apply Subtype.ext
    let D₀ := coordinateTangentMap eFrame.toBialgHom D
    have hn := DFunLike.congr_fun J.levi_inclusion D₀
    have h₀ := DFunLike.congr_fun J.data.outer.parabolicData.compact.inclusion_eq D₀
    have ht₀ : J.data.outer.parabolicData.compact.tangent D₀ = coordinateTangentMap r₀ D₀ :=
      tangentFunctional_injective ((J.data.outer.parabolicData.compact.tangent_eq D₀).symm.trans
        (coordinateTangentMap_functional r₀ D₀).symm)
    have ht := coordinateTangentMap_conjugateInclusion hBₓ k r₀ rₓ eFrame.toBialgHom hConj D
    have hk := (P₀).algebraicPair.inclusion_conjugateTangent (P₀).preservesBracket
      (P₀).adjoint_differential
      (LieAlgebra.center_eq_bot (R := ℂ) («L» := ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ))
      k (coordinateTangentMap rₓ D)
    calc
      (jₓ (Qₓ.inclusion D)).val = atPoint k.ofConv (P₀).adjoint
          ((P₀).inclusion (coordinateTangentMap rₓ D)) := hjₓ _
      _ = (P₀).inclusion (conjugateTangent k (coordinateTangentMap rₓ D)) := hk
      _ = (P₀).inclusion (J.data.outer.parabolicData.compact.tangent D₀) := by rw [ht₀, ht]
      _ = (J.leviPair.inclusion D₀).val := h₀.symm.trans hn.symm
  proof_checkpoint "hAdjₓ"
  have hAdjₓ (q : Bₓ →ₐ[ℂ] ℂ) (X : lemma47OriginalSplitLeviLie r x.val) :
      jₓ (atPoint q Qₓ.adjoint X) = atPoint (q.comp eFrame.toBialgHom.toAlgHom) J.leviPair.adjoint (jₓ X) := by
    apply Subtype.ext
    let q₀ := q.comp eFrame.toBialgHom.toAlgHom
    let u := WithConv.toConv (q.comp rₓ.toAlgHom)
    let v := WithConv.toConv (q₀.comp r₀.toAlgHom)
    have h₁ : (atPoint q Qₓ.adjoint X).val = atPoint u.ofConv (P₀).adjoint X.val :=
      (atPoint_natural q (lemma47OriginalSplitLeviLie r x.val).incl.toLinearMap
        (lemma47SplitLeviPair_adjoint x.val) X).symm.trans
        (pairCoordinate_corestrict_atPoint rₓ (P₀).adjoint q X.val)
    have hR : J.data.outer.parabolicData.ambientPair.adjoint =
        corestrictRationalComodule r₀.toCoalgHom (P₀).adjoint :=
      TauCeti.Comodule.ext J.data.outer.parabolicData.compact.adjoint_eq
    have h₀ : (atPoint q₀ J.leviPair.adjoint (jₓ X)).val =
        atPoint v.ofConv (P₀).adjoint (atPoint k.ofConv (P₀).adjoint X.val) := by
      refine (atPoint_natural q₀ (G).levi.incl.toLinearMap J.levi_adjoint (jₓ X)).symm.trans ?_
      change atPoint q₀ J.data.outer.parabolicData.ambientPair.adjoint (jₓ X).val = _
      rw [hR, hjₓ]
      exact pairCoordinate_corestrict_atPoint r₀ (P₀).adjoint q₀ _
    have hkv : k * u = v * k := hConj q
    exact (hjₓ (atPoint q Qₓ.adjoint X)).trans ((congrArg (atPoint k.ofConv (P₀).adjoint) h₁).trans
      ((atPoint_convMul (P₀).adjoint k u X.val).symm.trans
        ((congrArg (fun g ↦ atPoint (WithConv.ofConv g) (P₀).adjoint X.val) hkv).trans
          ((atPoint_convMul (P₀).adjoint v k X.val).trans h₀.symm))))
  proof_checkpoint "ZSplit"
  let ZSplit := pairCoordinateTransport J.leviPair Qₓ eFrame.toBialgHom jₓ hiₓ hAdjₓ hBₓ Z
  let NFlag (c : Flag) := lemma47SplitNormalizedData (grading c)
  let leviFlag (c : Flag) := lemma47AssociatedLeviLieMap x.val (grading c) (hSameBlocks c)
  let ZFlag (c : Flag) := (lemma47AssociatedLeviTransport x.val (grading c) (hSameBlocks c)
    (compactTransport c).toBialgHom (hCompactTransport c)).obj ZSplit
  let BFlag (c : Flag) := ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (grading c)
  let rFlag (c : Flag) := lemma47SplitCompactComplexRestriction (grading c)
  let ψ (c : Flag) := eFrame.trans (compactTransport c)
  let κ (c : Flag) : (BFlag c →ₐ[ℂ] ℂ) ≃ (O →ₐ[ℂ] ℂ) :=
    { toFun := fun q ↦ q.comp (ψ c).toAlgEquiv.toAlgHom
      invFun := fun q ↦ q.comp (ψ c).symm.toAlgEquiv.toAlgHom
      left_inv := fun q ↦ AlgHom.ext fun b ↦ congrArg q ((ψ c).apply_symm_apply b)
      right_inv := fun q ↦ AlgHom.ext fun b ↦ congrArg q ((ψ c).symm_apply_apply b) }
  have hBFlag (c : Flag) : AlgebraicPointsSeparate (BFlag c) := by
    intro a b hab
    apply (ψ c).symm.injective
    apply hO
    intro q
    exact hab ((κ c).symm q)
  have hκComp (c : Flag) (q : BFlag c →ₐ[ℂ] ℂ) :
      (q.comp (compactTransport c).toAlgEquiv.toAlgHom).comp eFrame.toAlgEquiv.toAlgHom = κ c q :=
    AlgHom.ext fun _ ↦ rfl
  have hκFlag (c : Flag) (q : BFlag c →ₐ[ℂ] ℂ) : k * WithConv.toConv (q.comp (rFlag c).toAlgHom) =
      WithConv.toConv ((κ c q).comp r₀.toAlgHom) * k := by
    have hh := hConj (q.comp (compactTransport c).toAlgEquiv.toAlgHom)
    have he : (q.comp (compactTransport c).toAlgEquiv.toAlgHom).comp rₓ.toAlgHom =
        q.comp (rFlag c).toAlgHom := by
      rw [AlgHom.comp_assoc]
      exact congrArg (fun f ↦ q.comp f) (congrArg BialgHom.toAlgHom (hCompactTransport c))
    exact (congrArg (fun a ↦ k * WithConv.toConv a) he.symm).trans
      (hh.trans (congrArg (fun a : O →ₐ[ℂ] ℂ ↦ WithConv.toConv (a.comp r₀.toAlgHom) * k)
        (hκComp c q)))
  let flagFibre (c : Flag) := lemma47AssociatedLeviFibre x.val (grading c) (hSameBlocks c)
    (compactTransport c).toBialgHom (hCompactTransport c) ZSplit
  let UFrame : Z.V ≃ₗ[ℂ] ZSplit.V :=
    planeRay_frameFibre J.leviPair Qₓ eFrame.toBialgHom jₓ hiₓ hAdjₓ hBₓ Z
  let UFlag (c : Flag) := UFrame.trans (flagFibre c).symm
  have hFramePoint (p : Bₓ →ₐ[ℂ] ℂ) (z : Z.V) :
      UFrame (atPoint (p.comp eFrame.toBialgHom.toAlgHom) Z.coaction z) =
        atPoint p ZSplit.coaction (UFrame z) :=
    planeRay_frame_atPoint J.leviPair Qₓ eFrame.toBialgHom jₓ hiₓ hAdjₓ hBₓ Z p z
  have hAssocPoint (c : Flag) (q : BFlag c →ₐ[ℂ] ℂ) (z : ZSplit.V) :
      (flagFibre c).symm (atPoint (q.comp (compactTransport c).toBialgHom.toAlgHom)
        ZSplit.coaction z) = atPoint q (ZFlag c).coaction ((flagFibre c).symm z) :=
    lemma47AssociatedLevi_atPoint x.val (grading c) (hSameBlocks c)
      (compactTransport c).toBialgHom (hCompactTransport c) ZSplit q z
  have hUFlag (c : Flag) (q : BFlag c →ₐ[ℂ] ℂ) (z : Z.V) :
      UFlag c (atPoint (κ c q) Z.coaction z) = atPoint q (ZFlag c).coaction (UFlag c z) :=
    planeRay_compose_point UFrame (flagFibre c).symm
      (fun p : O →ₐ[ℂ] ℂ ↦ atPoint p Z.coaction)
      (atPoint (q.comp (compactTransport c).toBialgHom.toAlgHom) ZSplit.coaction)
      (atPoint q (ZFlag c).coaction) _ (κ c q) (hκComp c q)
      (hFramePoint (q.comp (compactTransport c).toBialgHom.toAlgHom)) (hAssocPoint c q) z
  let NStart := NFlag first
  let jStart := leviFlag first
  let ZStart := ZFlag first
  proof_checkpoint "hStartProj"
  have hStartProj (X : lemma47OriginalSplitParabolicLie r (grading first)) :
      jₓ (jStart (NStart.parabolicData.projection X)) = J.data.outer.parabolicData.projection (pStart X) := by
    apply Subtype.ext
    apply (centralRealSplitCoordinates s hs).injective
    apply Subtype.ext
    ext i j
    change (centralRealSplitCoordinates s hs (jₓ (jStart (NStart.parabolicData.projection X))).val).val i j =
      (centralRealSplitCoordinates s hs (J.data.outer.parabolicData.projection (pStart X)).val).val i j
    rw [hjₓ, centralOrdinaryFramePoint_adjoint, hProj (pStart X) i j, hpStart X,
      centralOrdinaryFramePoint_adjoint hs X.val]
    change (symplecticComplexification (I := Fin r)
      (lemma47OriginalSplitLeviProjection r (grading first) X).val).val i j = _
    have hb := hSameBlocks first i j
    dsimp only [wₓ] at hb
    rw [lemma47OriginalSplitLeviProjection_entry r (grading first) X i j]
    exact ite_cond_congr (propext hb.symm)
  let UStart : Z.V ≃ₗ[ℂ] ZStart.V := UFlag first
  proof_checkpoint "hKStart"
  have hKStart (X : lemma47OriginalSplitParabolicLie r (grading first)) :
      J.data.outer.parabolicData.projection (pStart X) = 0 ↔ NStart.parabolicData.projection X = 0 := by
    have hinj : Function.Injective jStart := by
      intro a b h
      have hval := congrArg (fun z : lemma47OriginalSplitLeviLie r x.val ↦ z.val) h
      exact Subtype.ext hval
    rw [← hStartProj]
    exact ⟨fun h ↦ (hjInjective.comp hinj) (by simpa only [Function.comp_apply, map_zero] using h),
      fun h ↦ by rw [h, map_zero, map_zero]⟩
  proof_checkpoint "hStartAction"
  have hStartAction (X : lemma47OriginalSplitParabolicLie r (grading first)) (z : Z.V) :
      UStart (Z.action (J.data.outer.parabolicData.projection (pStart X)) z) =
        ZStart.action (NStart.parabolicData.projection X) (UStart z) := by
    change Z.action (J.data.outer.parabolicData.projection (pStart X)) z =
      Z.action (jₓ (jStart (NStart.parabolicData.projection X))) z
    exact congrArg (fun y : (G).levi ↦ Z.action y z) (hStartProj X).symm
  proof_checkpoint "hStartFamily"
  have hStartFamily (v : SignDeformationRay) :=
    J.data.outer.exists_parameterIso_of_compact_conjugacy_normalized (P₀).preservesBracket
      (J.data.outerSplit.character (rayParameter v)) Z NStart
      (zeroPrincipalStageParameter (grading first) (φ v first)) ZStart hO (hBFlag first) k pStart
      (fun X ↦ (hpStart X).symm) (κ first) (hκFlag first) UStart
      (J.data.outerSplit.compact_trivial (rayParameter v)) rfl (hUFlag first) hStartAction
      hKStart (hStartDifferential v)
  proof_checkpoint "eStart"
  let eStart (v : SignDeformationRay) := Classical.choose (hStartFamily v)
  proof_checkpoint "heStart"
  have heStart (v : SignDeformationRay) := Classical.choose_spec (hStartFamily v)
  proof_checkpoint "θL"
  let θL := centralSignCartanOnLevi hs hp η hη hlen hform J
  have hθL : Function.Involutive θL := centralSignCartanOnLevi_involutive hs hp η hη hlen hform J
  have hθPlane (i : OrdinaryInduction.LinearLeviPlaneIndices (Fib)) (X : (G).levi) :
      OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (Pℓ) (coords) i (θL X) =
        RealPlane.planeInverseTransposeLieEquiv
          (OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (Pℓ) (coords) i X) := by
    rw [centralLinearLevi_plane_matrix, centralLinearLevi_plane_matrix,
      ← RealPlane.planeTracelessProjection_inverseTranspose]
    congr 1
    change ((centralRealSplitCoordinates s hs (complexificationLieEquiv (P₀).theta X.val)).val).submatrix _ _ = _
    rw [centralOrdinaryFrame_cartan_matrix hs]
    rfl
  have hCartanFrame := Z₀.exists_cartanEquiv θL hθPlane
  obtain ⟨UCartan, hUCartan, hCompactCartan⟩ := hCartanFrame
  let last := path (Fin.last l)
  let NOpp := centralSignOppositeNormalizedData hs hp η hη hlen hform J
  let NEnd := NFlag last
  let jEnd := leviFlag last
  let ZEnd := ZFlag last
  proof_checkpoint "hEndProj"
  have hEndProj (X : lemma47OriginalSplitParabolicLie r (grading last)) :
      θL (jₓ (jEnd (NEnd.parabolicData.projection X))) = NOpp.parabolicData.projection (pEnd X) := by
    have hOppositeProjection := centralSignOppositeProjection_exists hs hp η hη hlen hform J (pEnd X)
    obtain ⟨Y', hY', hpY'⟩ := hOppositeProjection
    have hCompare :
        θL (jₓ (jEnd (NEnd.parabolicData.projection X))) =
          J.data.outer.parabolicData.projection Y' := by
      apply Subtype.ext
      apply (centralRealSplitCoordinates s hs).injective
      apply Subtype.ext
      ext i j
      change (centralRealSplitCoordinates s hs
        (θL (jₓ (jEnd (NEnd.parabolicData.projection X)))).val).val i j =
        (centralRealSplitCoordinates s hs (J.data.outer.parabolicData.projection Y').val).val i j
      rw [hProj Y' i j, hY', centralOrdinaryFrame_cartan_matrix hs, Matrix.neg_apply,
        Matrix.transpose_apply, hpEnd X, centralOrdinaryFramePoint_adjoint hs X.val]
      change (centralRealSplitCoordinates s hs
        (complexificationLieEquiv (P₀).theta (jₓ (jEnd (NEnd.parabolicData.projection X))).val)).val i j = _
      rw [centralOrdinaryFrame_cartan_matrix hs, Matrix.neg_apply, Matrix.transpose_apply,
        hjₓ, centralOrdinaryFramePoint_adjoint]
      change -((symplecticComplexification (I := Fin r)
        (lemma47OriginalSplitLeviProjection r (grading last) X).val).val j i) = _
      have hb := hSameBlocks last j i
      dsimp only [wₓ] at hb
      rw [lemma47OriginalSplitLeviProjection_entry r (grading last) X j i, neg_ite, neg_zero]
      exact ite_cond_congr (propext (hb.symm.trans eq_comm))
    exact hCompare.trans hpY'
  proof_checkpoint "hKEnd"
  have hKEnd (X : lemma47OriginalSplitParabolicLie r (grading last)) :
      NOpp.parabolicData.projection (pEnd X) = 0 ↔ NEnd.parabolicData.projection X = 0 := by
    have hinj : Function.Injective jEnd := by
      intro a b h
      have hval := congrArg (fun z : lemma47OriginalSplitLeviLie r x.val ↦ z.val) h
      exact Subtype.ext hval
    rw [← hEndProj]
    exact ⟨fun h ↦ (hθL.injective.comp (hjInjective.comp hinj))
      (by simpa only [Function.comp_apply, map_zero] using h),
      fun h ↦ by rw [h, map_zero, map_zero, map_zero]⟩
  let UEnd : Z.V ≃ₗ[ℂ] ZEnd.V := UCartan.trans (UFlag last)
  have hUEnd (q : BFlag last →ₐ[ℂ] ℂ) (z : Z.V) :
      UEnd (atPoint (κ last q) Z.coaction z) = atPoint q ZEnd.coaction (UEnd z) := by
    exact (congrArg (UFlag last)
      (atPoint_natural (κ last q) UCartan.toLinearMap hCompactCartan z).symm).trans
        (hUFlag last q (UCartan z))
  have hEndAction (X : lemma47OriginalSplitParabolicLie r (grading last)) (z : Z.V) :
      UEnd (Z.action (NOpp.parabolicData.projection (pEnd X)) z) =
        ZEnd.action (NEnd.parabolicData.projection X) (UEnd z) := by
    change UCartan (Z.action (NOpp.parabolicData.projection (pEnd X)) z) =
      Z.action (jₓ (jEnd (NEnd.parabolicData.projection X))) (UCartan z)
    rw [← hEndProj, hUCartan, hθL]
  proof_checkpoint "hEndFamily"
  have hEndFamily (v : SignDeformationRay) :=
    let χOpp := centralSignOppositeCharacter hs hp η hη hlen hform J (rayParameter v)
    NOpp.exists_parameterIso_of_compact_conjugacy_normalized (P₀).preservesBracket
      χOpp Z NEnd (zeroPrincipalStageParameter (grading last) (φ v last)) ZEnd hO (hBFlag last)
      k pEnd (fun X ↦ (hpEnd X).symm) (κ last) (hκFlag last)
      UEnd (J.data.outerSplit.compact_trivial (-(rayParameter v))) rfl
      hUEnd hEndAction hKEnd (hEndDifferential v)
  proof_checkpoint "eEndOpp"
  let eEndOpp (v : SignDeformationRay) := Classical.choose (hEndFamily v)
  have heEndOpp (v : SignDeformationRay) := Classical.choose_spec (hEndFamily v)
  proof_checkpoint "eEnd"
  let eEnd (v : SignDeformationRay) := eOpp v ≪≫ eEndOpp v
  let XFlag (v : SignDeformationRay) (c : Flag) := (F v c).obj ZSplit
  have hIncrement (v : SignDeformationRay) (i : Fin r) :
      u v (centralSplitAxis s hs i) = u v₀ (centralSplitAxis s hs i) + v.val * dM.val i := by
    let q := centralSplitAxis s hs i
    change u v q = u v₀ q + v.val * (if q ∈ M.map ⟨Subtype.val, Subtype.val_injective⟩ then 1 else 0)
    have he := centralOrdinaryFactorExponent_add_movingLineDirection hs hp η hη hlen hform ν M (v.val : ℂ) q
    simpa [u, rayParameter, mul_ite, q] using he
  have hMovingRefineFirst (i j : Fin r ⊕ Fin r) (hij : wₓ dM.val i < wₓ dM.val j) :
      wₓ (grading first) i < wₓ (grading first) j := by
    rw [hFirstGrading]
    exact hNested i j hij
  have hMovingRefineZero (i j : Fin r ⊕ Fin r) (hij : wₓ dM.val i < wₓ dM.val j) :
      wₓ (grading (path 0)) i < wₓ (grading (path 0)) j := by
    have hy := (centralMovingIntermediate_signed_lt hs x M i j).mpr (Or.inl hij)
    change wₓ y.val i < wₓ y.val j at hy
    rw [← hLift y i, ← hLift y j] at hy
    exact (hLiftOrder (path 0).val i j).mp ((hStart (axis i) (axis j)).mpr hy)
  let cL := centralOrdinaryParameterRow hs hp η hη hlen hform J ν
  have hcL (i : Fin r) : cL i = u v₀ (centralSplitAxis s hs i) := by
    change centralOrdinaryParameterRow hs hp η hη hlen hform J ν i = _
    rw [centralOrdinaryParameterRow_eq_factorExponent hs hp η hη hlen hform J ν]
    simp [u, rayParameter] <;> rfl
  have hcL_nonneg (i : Fin r) : 0 ≤ cL i := by
    rw [hcL]
    simpa [u, rayParameter] using hn (centralSplitAxis s hs i)
  have hRefineL (i j : Fin r ⊕ Fin r) (hij : wₓ cL i < wₓ cL j) :
      wₓ (grading first) i < wₓ (grading first) j := by
    rw [hFirstGrading]
    exact centralOrdinaryGrading_strict_of_parameterRow hs hp η hη hlen hform J ν hν x hx i j hij
  have hLeftRestriction := exists_splitStageCompactRestriction (grading first) cL hRefineL
  obtain ⟨fL, hfL⟩ := hLeftRestriction
  have hdM (i : Fin r) : dM.val i = if h ≤ cL i then 1 else 0 := by
    rw [hcL]
    have he := congrFun (centralMovingLineSplitFunctions_eq_cutoff_of_plane_bound hs
      (centralOrdinaryFactorExponent hs hp η hη hlen hform ν) h hpCut) i
    simpa [dM, M, centralSignRayLines, u, rayParameter] using he
  let φL (v : SignDeformationRay) := zeroSignRay_outerExponent h v.val
  have hφL (v : SignDeformationRay) (i : Fin r) : φ v first (grading first i) = φL v (cL i) + 0 := by
    rw [hφAxis, hIncrement, ← hcL, hdM i]
    have hi : ¬ cL i ≤ -h := not_le.mpr ((neg_neg_of_pos hcutPos).trans_le (hcL_nonneg i))
    simp only [φL, zeroSignRay_outerExponent, if_neg hi, add_zero]
    split_ifs <;> simp
  have hStagesL (v : SignDeformationRay) := splitStage_exists_iso_of_exponents (grading first) cL
    hRefineL fL hfL (hBFlag first) (φ v first) (φL v) (fun _ ↦ 0) (hφOdd v first)
    (zeroSignRay_outerExponent_odd h v.val hcutPos) (fun _ ↦ neg_zero.symm) (hφL v) ZStart
  let xRay (v : SignDeformationRay) := centralOrdinaryParameterRow hs hp η hη hlen hform J (rayParameter v)
  have hxAxis (v : SignDeformationRay) (i : Fin r) : xRay v i = u v (centralSplitAxis s hs i) :=
    congrFun (centralOrdinaryParameterRow_eq_factorExponent hs hp η hη hlen hform J (rayParameter v)) i
  have hxShift (v : SignDeformationRay) (i : Fin r) :
      xRay v i = cL i + v.val * (if h ≤ cL i then 1 else 0) := by
    rw [hxAxis, hIncrement, ← hcL, hdM]
  have hxGap (i : Fin r) : cL i ≤ ℓ ∨ h ≤ cL i := by
    rw [hcL]
    simpa [u, rayParameter] using hg (centralSplitAxis s hs i)
  have hStartDominant (v : SignDeformationRay) (p q : Fin r ⊕ Fin r)
      (hpq : wₓ (grading first) p < wₓ (grading first) q) : wₓ (xRay v) p ≤ wₓ (xRay v) q := by
    apply le_of_not_gt
    intro h
    have h' := centralOrdinaryGrading_strict_of_parameterRow hs hp η hη hlen hform J ν hν x hx q p
      ((horder v q p).mp h)
    rw [hFirstGrading] at hpq
    exact (not_lt_of_gt hpq) h'
  have hWallParameter (v : SignDeformationRay) (i : Fin l) (p q : Fin r ⊕ Fin r)
      (hin : wₓ (grading (path i.castSucc)) p < wₓ (grading (path i.castSucc)) q)
      (hout : wₓ (grading (path i.succ)) q < wₓ (grading (path i.succ)) p) :
      1 < wₓ (xRay v) q - wₓ (xRay v) p ∧
        (Sum.elim id id p = Sum.elim id id q → 2 < wₓ (xRay v) q - wₓ (xRay v) p) := by
    have hin' := (hLiftOrder (path i.castSucc).val p q).mpr hin
    have hout' := (hLiftOrder (path i.succ).val q p).mpr hout
    have he : w (row (times i)) (axis p) = w (row (times i)) (axis q) := by
      apply le_antisymm
      · exact le_of_not_gt (fun h ↦ (not_lt_of_gt hin') ((hWall i).2.2 _ _ h).1)
      · exact le_of_not_gt (fun h ↦ (not_lt_of_gt hout') ((hWall i).2.2 _ _ h).2)
    have hgrade := (hWallGrade i p q hin' he).1
    rw [show xRay v = (fun i ↦ cL i + v.val * (if h ≤ cL i then 1 else 0))
      from funext (hxShift v)]
    have h := signed_cutoff_ray_difference cL ℓ h v.val hℓ hgap v.property hcL_nonneg hxGap q p
      (by simpa only [← hdM] using hgrade)
    exact ⟨h.1, fun he ↦ h.2 he.symm⟩
  proof_checkpoint "hKnappStein"
  have hKnappStein :=
    mixedSplitFlag_normalized_knappStein_family hs hp η hη hlen hform
      J hJ Z S Z₀ x hx eFrame hConj jₓ hjₓ hiₓ hAdjₓ hBₓ grading hSameBlocks
      (fun a ↦ (compactTransport a).toBialgHom) hCompactTransport xRay φ hφOdd
      (fun v a i ↦ by rw [hφAxis, hxAxis])
  obtain ⟨KS, hRegComp, hRegCone, hKSCompact, hKSLift, hKSPositive⟩ := hKnappStein
  have hFirst (v : SignDeformationRay) : KS.regular v first (path 0) :=
    hRegCone v _ _ (fun p q hin _ ↦ hStartDominant v p q hin)
  have hWallReg (v : SignDeformationRay) (i : Fin l) :
      KS.regular v (path i.castSucc) (path i.succ) :=
    hRegCone v _ _ (fun p q hin hout ↦
      (sub_pos.mp (zero_lt_one.trans (hWallParameter v i p q hin hout).1)).le)
  have hForward (v : SignDeformationRay) (i k : Fin (l + 1)) (hik : i ≤ k) :=
    KS.regular_of_adjacent hRegComp v path (hWallReg v) i k hik
  have hLong (v : SignDeformationRay) : KS.regular v first (path (Fin.last l)) :=
    hRegComp v _ _ _ (hFirst v) (hForward v 0 (Fin.last l) (Fin.zero_le _))
  have hActive (i : Fin l) : ∃ p q : Fin r ⊕ Fin r,
      axis p ≠ axis q ∧ w (row (times i)) (axis p) = w (row (times i)) (axis q) ∧
      w (path i.castSucc).val (axis p) < w (path i.castSucc).val (axis q) ∧
      wₓ dM.val p < wₓ dM.val q ∧
      w (path i.succ).val (axis q) < w (path i.succ).val (axis p) := by
    have hActivePair := (ht (times i)).mp ⟨i, rfl⟩
    obtain ⟨_, a, b, hab, he⟩ := hActivePair
    have hab' : a ≠ b := fun e ↦ hab (congrArg (w (block y)) e)
    have hAxisA := hAxis a
    obtain ⟨p, rfl⟩ := hAxisA
    have hAxisB := hAxis b
    obtain ⟨q, rfl⟩ := hAxisB
    rcases lt_or_gt_of_ne ((path i.castSucc).property.ne hab') with h | h
    · exact ⟨p, q, hab', he, h, hWallGrade i p q h he⟩
    · exact ⟨q, p, hab'.symm, he.symm, h, hWallGrade i q p h he.symm⟩
  have hMovingOfGrade (p : Fin r ⊕ Fin r) (hp : wₓ dM.val p ≠ 0) :
      let q := Sum.elim id id (axis p)
      ∃ i ∈ M, i.val = q := by
    have hm (i : Fin r) (hi : dM.val i ≠ 0) : ∃ j ∈ M, j.val = centralSplitAxis s hs i := by
      change (if centralSplitAxis s hs i ∈ M.map ⟨Subtype.val, Subtype.val_injective⟩
        then (1 : ℝ) else 0) ≠ 0 at hi
      by_cases hmem : centralSplitAxis s hs i ∈ M.map ⟨Subtype.val, Subtype.val_injective⟩
      · exact Finset.mem_map.mp hmem
      · exact False.elim (hi (if_neg hmem))
    cases p with
    | inl i => exact hm i hp
    | inr i => exact hm i (neg_ne_zero.mp hp)
  let wall (i : Fin l) := (block.symm (row (times i))).val
  have hLeftRef (i : Fin l) (p q : Fin r ⊕ Fin r) (hpq : wₓ (wall i) p < wₓ (wall i) q) :
      wₓ (grading (path i.castSucc)) p < wₓ (grading (path i.castSucc)) q :=
    (hLiftOrder (path i.castSucc).val p q).mp
      ((hWall i).2.2 (axis p) (axis q) ((hLiftOrder (row (times i)) p q).mpr hpq)).1
  have hRightRef (i : Fin l) (p q : Fin r ⊕ Fin r) (hpq : wₓ (wall i) p < wₓ (wall i) q) :
      wₓ (grading (path i.succ)) p < wₓ (grading (path i.succ)) q :=
    (hLiftOrder (path i.succ).val p q).mp
      ((hWall i).2.2 (axis p) (axis q) ((hLiftOrder (row (times i)) p q).mpr hpq)).2
  choose fWL hfWL using fun i : Fin l ↦
    exists_splitStageCompactRestriction (grading (path i.castSucc)) (wall i) (hLeftRef i)
  choose fWR hfWR using fun i : Fin l ↦
    exists_splitStageCompactRestriction (grading (path i.succ)) (wall i) (hRightRef i)
  let WL (i : Fin l) := grading (path i.castSucc)
  let WR (i : Fin l) := grading (path i.succ)
  let WOut (i : Fin l) := lemma47SplitNormalizedData (wall i)
  let Wχ (i : Fin l) := zeroPrincipalStageParameter (wall i) (fun _ ↦ 0)
  let WF (i : Fin l) := (WOut i).parameterFunctor (Wχ i) (P₀).preservesBracket
  let WLI (i : Fin l) :=
    splitStageNormalizedData (WL i) (wall i) (fWL i) (hfWL i) (hBFlag (path i.castSucc))
  let WRI (i : Fin l) :=
    splitStageNormalizedData (WR i) (wall i) (fWR i) (hfWR i) (hBFlag (path i.succ))
  let WIχL (v : SignDeformationRay) (i : Fin l) :=
    splitStageInnerParameter (WL i) (wall i) (fWL i) (hfWL i) (hBFlag (path i.castSucc))
      (zeroPrincipalStageParameter (WL i) (φ v (path i.castSucc)))
  let WIχR (v : SignDeformationRay) (i : Fin l) :=
    splitStageInnerParameter (WR i) (wall i) (fWR i) (hfWR i) (hBFlag (path i.succ))
      (zeroPrincipalStageParameter (WR i) (φ v (path i.succ)))
  let WILeft (v : SignDeformationRay) (i : Fin l) :=
    ((WLI i).parameterFunctor (WIχL v i) (splitStage_levi_preservesBracket (wall i))).obj
      (ZFlag (path i.castSucc))
  let WIRight (v : SignDeformationRay) (i : Fin l) :=
    ((WRI i).parameterFunctor (WIχR v i) (splitStage_levi_preservesBracket (wall i))).obj
      (ZFlag (path i.succ))
  choose eWL heWL using fun (v : SignDeformationRay) (i : Fin l) ↦
    splitStage_exists_iso_of_exponents (WL i) (wall i) (hLeftRef i) (fWL i) (hfWL i)
      (hBFlag (path i.castSucc)) (φ v (path i.castSucc)) (fun _ ↦ 0) (φ v (path i.castSucc))
      (hφOdd v _) (fun _ ↦ neg_zero.symm) (hφOdd v _) (fun _ ↦ (zero_add _).symm)
      (ZFlag (path i.castSucc))
  choose eWR heWR using fun (v : SignDeformationRay) (i : Fin l) ↦
    splitStage_exists_iso_of_exponents (WR i) (wall i) (hRightRef i) (fWR i) (hfWR i)
      (hBFlag (path i.succ)) (φ v (path i.succ)) (fun _ ↦ 0) (φ v (path i.succ))
      (hφOdd v _) (fun _ ↦ neg_zero.symm) (hφOdd v _) (fun _ ↦ (zero_add _).symm)
      (ZFlag (path i.succ))
  let adjacent (v : SignDeformationRay) (i : Fin l) :=
    KS.operator v (path i.castSucc) (path i.succ) (hWallReg v i)
  -- At each wall only the compact multiplicity space enters the argument.
  let wallInjective (τ : CompactType (compactSymplecticCoordinateAlgebra r))
      (v : SignDeformationRay) (i : Fin l) (F : WILeft v i ⟶ WIRight v i) : Prop :=
    let C := ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (wall i)
    letI := corestrictRationalComodule
      (lemma47SplitCompactComplexRestriction (wall i)).toCoalgHom τ.action
    letI := (WILeft v i).coaction
    ∀ f g : TauCeti.Comodule.Hom ℂ C (Fin τ.dim → ℂ) (WILeft v i).V,
      (∀ x, PairModule.linearMap F (f x) = PairModule.linearMap F (g x)) → f = g
  proof_checkpoint "hWallLocal"
  have hWallLocal (τ : CompactType (compactSymplecticCoordinateAlgebra r))
      (hτ : ExteriorTensorDetInverseEmbedding τ) (v : SignDeformationRay) (i : Fin l) :
      ∃ F : WILeft v i ⟶ WIRight v i,
        adjacent v i ≫ (eWR v i).hom = (eWL v i).hom ≫ (WF i).map F ∧
        wallInjective τ v i F := by
    have hLiftInStages := by
      checked_auxiliary =>
        exact hKSLift v
          (path i.castSucc) (path i.succ) (hWallReg v i) (wall i)
          (hLeftRef i) (hRightRef i) (fWL i) (hfWL i) (hBFlag (path i.castSucc))
          (fWR i) (hfWR i) (hBFlag (path i.succ)) (fun _ ↦ 0) (φ v (path i.castSucc))
          (φ v (path i.succ)) (fun _ ↦ (zero_add _).symm) (fun _ ↦ (zero_add _).symm)
          (eWL v i) (eWR v i) (heWL v i) (heWR v i)
    refine Exists.elim hLiftInStages fun Fwall hFactor ↦ ?_
    let injectiveOnType := wallInjective τ v i Fwall
    suffices injectiveOnType from ⟨Fwall, hFactor.1, this⟩
    have hNormalizingLine := hFactor.2.1
    have hNormalizingPlane := hFactor.2.2
    refine Exists.elim (hActive i) fun p hq ↦ Exists.elim hq fun q hCross ↦ ?_
    have hpq := hCross.1
    have he := hCross.2.1
    have hleft := hCross.2.2.1
    have hgrade := hCross.2.2.2.1
    have hr := hCross.2.2.2.2
    have hL (k : Fin r ⊕ Fin r) : w (path i.castSucc).val (axis k) = wₓ (WL i) k :=
      hLiftBlock (path i.castSucc).val k
    have hC (k : Fin r ⊕ Fin r) : w (row (times i)) (axis k) = wₓ (wall i) k :=
      hLiftBlock (row (times i)) k
    have hmovingBlock :
        (∃ j ∈ M, j.val = Sum.elim id id (axis p)) ∨
        (∃ j ∈ M, j.val = Sum.elim id id (axis q)) := by
      by_cases h0 : wₓ dM.val p = 0
      · exact Or.inr (hMovingOfGrade q (ne_of_gt (h0 ▸ hgrade)))
      · exact Or.inl (hMovingOfGrade p h0)
    have hsupport (a b : Fin (r - s) ⊕ Fin (r - s)) (hab : a ≠ b)
        (hab' : w (row (times i)) a = w (row (times i)) b) :
        ∀ k, (k = Sum.elim id id (axis p) ∨ k = Sum.elim id id (axis q)) ↔
          (k = Sum.elim id id a ∨ k = Sum.elim id id b) :=
      hSingleWall (times i) (axis p) (axis q) a b hpq hab he hab'
    have hCollisionChoice := signedFlagWall_collision_class (row (times i))
      (axis p) (axis q) hpq he hsupport
    have hclass := hCollisionChoice.1
    have hnonzero := hCollisionChoice.2
    have hActiveClass (k : Fin r ⊕ Fin r) :
        wₓ (wall i) k = wₓ (wall i) p ↔ axis k = axis p ∨ axis k = axis q := by
      rw [← hC k, ← hC p]
      exact hclass (axis k)
    have hActiveNonzero (h : Sum.elim id id (axis p) ≠ Sum.elim id id (axis q)) :
        wₓ (wall i) p ≠ 0 := by
      rw [← hC p]
      exact hnonzero h
    let Eblock := signedFlagWall_fibreEquiv (wall i) (wₓ (wall i) p) axis
      (axis p) (axis q) hpq hActiveClass
    have hMovingLine : s ≤ (Sum.elim id id (axis p)).val ∨ s ≤ (Sum.elim id id (axis q)).val := by
      rcases hmovingBlock with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
      · exact Or.inl (hj ▸ j.property)
      · exact Or.inr (hj ▸ j.property)
    have hActiveCard :
        Fintype.card (lemma47SplitFibre (wall i) (wₓ (wall i) p)) =
          (if (Sum.elim id id (axis p)).val < s then 2 else 1) +
          (if (Sum.elim id id (axis q)).val < s then 2 else 1) := by
      rw [← Fintype.card_congr Eblock, Fintype.card_sum]
      exact congrArg₂ (· + ·) (centralSignedSplitAxis_fibre_card s hs (axis p))
        (centralSignedSplitAxis_fibre_card s hs (axis q))
    have hEndCard (h : Sum.elim id id (axis p) = Sum.elim id id (axis q)) :
        Fintype.card (lemma47SplitFibre (wall i) (wₓ (wall i) p)) = 2 := by
      have hp : s ≤ (Sum.elim id id (axis p)).val :=
        hMovingLine.elim id (fun hq ↦ h.symm ▸ hq)
      rw [hActiveCard, ← h, if_neg (not_lt_of_ge hp)]
    have hLineFibre (a k : Fin r ⊕ Fin r) (ha : s ≤ (Sum.elim id id (axis a)).val)
        (hk : axis k = axis a) : k = a := by
      have hc := centralSignedSplitAxis_fibre_card s hs (axis a)
      rw [if_neg (not_lt_of_ge ha)] at hc
      haveI : Subsingleton {u : Fin r ⊕ Fin r // axis u = axis a} :=
        Fintype.card_le_one_iff_subsingleton.mp hc.le
      exact congrArg Subtype.val
        (Subsingleton.elim (⟨k, hk⟩ : {u // axis u = axis a}) ⟨a, rfl⟩)
    have hAxisOpp (k : Fin r ⊕ Fin r) :
        axis (oppositeSignedSplitAxis k) = oppositeSignedSplitAxis (axis k) := by
      cases k <;> rfl
    have hWallEq : wₓ (wall i) p = wₓ (wall i) q :=
      ((hActiveClass q).mpr (Or.inr rfl)).symm
    have hWallDistinct : p ≠ q := fun h ↦ hpq (congrArg axis h)
    have hWeights := exteriorTensorType_wallCircleDegree τ hτ (wall i) hWallDistinct hWallEq
    let dτ := corestrictRationalComodule
      (lemma47SplitCompactComplexRestriction (wall i)).toCoalgHom τ.action
    let ω := zeroSignWallCircleCoordinate (wall i) hWallEq hWallDistinct
    have hCircleWeights := by
      checked_auxiliary =>
        exact algebraicCircle_boundedWeights ω dτ (-2) 2 (by
          intro k u hu he
          apply hWeights k u hu
          exact (congrArg (fun q : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (wall i)) →ₐ[ℂ] ℂ ↦
            atPoint q dτ u) (zeroSignWallCircleCoordinate_evaluation (wall i) hWallEq hWallDistinct
              (Units.mk0 2 (by norm_num)))).symm.trans he)
    have hRelativeRoots (a b : Fin r ⊕ Fin r)
        (hc : wₓ (wall i) a = wₓ (wall i) b) (hab : wₓ (WL i) a < wₓ (WL i) b) :
        (axis a = axis p ∧ axis b = axis q) ∨
          (axis a = oppositeSignedSplitAxis (axis q) ∧
            axis b = oppositeSignedSplitAxis (axis p)) := by
      rw [← hL a, ← hL b] at hab
      rw [← hC a, ← hC b] at hc
      exact signedFlagWall_ordered_collision hleft hab he hc hsupport
    have hOppAxis (a : Fin (r - s) ⊕ Fin (r - s)) :
        Sum.elim id id (oppositeSignedSplitAxis a) = Sum.elim id id a := by
      cases a <;> rfl
    have hTwoLineRoot
        (hp : s ≤ (Sum.elim id id (axis p)).val)
        (hq : s ≤ (Sum.elim id id (axis q)).val)
        (a b : Fin r ⊕ Fin r) (hab : wₓ (WL i) a < wₓ (WL i) b)
        (hc : wₓ (wall i) a = wₓ (wall i) b) :
        (a = p ∧ b = q) ∨
          (a = oppositeSignedSplitAxis q ∧ b = oppositeSignedSplitAxis p) := by
      checked_auxiliary =>
        rcases hRelativeRoots a b hc hab with h | h
        · exact Or.inl ⟨hLineFibre p a hp h.1, hLineFibre q b hq h.2⟩
        · have hp' : s ≤ (Sum.elim id id (axis (oppositeSignedSplitAxis p))).val := by
            simpa only [hAxisOpp, hOppAxis] using hp
          have hq' : s ≤ (Sum.elim id id (axis (oppositeSignedSplitAxis q))).val := by
            simpa only [hAxisOpp, hOppAxis] using hq
          exact Or.inr ⟨hLineFibre _ a hq' (h.1.trans (hAxisOpp q).symm),
            hLineFibre _ b hp' (h.2.trans (hAxisOpp p).symm)⟩
    have hTwoLineCompact
        (hp : s ≤ (Sum.elim id id (axis p)).val)
        (hq : s ≤ (Sum.elim id id (axis q)).val)
        (g : WithConv ((ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (wall i)) →ₐ[ℂ] ℂ)) :
        ∃ (b : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (WL i)) →ₐ[ℂ] ℂ) (z : ℂˣ),
          g = WithConv.toConv (b.comp (fWL i).toAlgHom) *
            zeroSignWallCircleHom (wall i) hWallEq (fun h ↦ hpq (congrArg axis h)) z := by
      checked_auxiliary =>
        have hplane (k : Fin r ⊕ Fin r) : wₓ (wall i) k = wₓ (wall i) p ↔ k = p ∨ k = q := by
          constructor
          · intro hk
            exact ((hActiveClass k).mp hk).imp (hLineFibre p k hp) (hLineFibre q k hq)
          · rintro (rfl | rfl)
            · rfl
            · exact hWallEq.symm
        refine splitFlagCompactPoint_fine_mul_circle (WL i) (wall i)
          (fun h ↦ hpq (congrArg axis h)) hWallEq (fWL i) (hfWL i) hplane ?_ g
        intro a b hc hab
        rcases lt_or_gt_of_ne hab with hab | hab
        · rcases hTwoLineRoot hp hq a b hab hc with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
        · rcases hTwoLineRoot hp hq b a hab hc.symm with h | h
          · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
    let X := WILeft v i
    let Y := WIRight v i
    let Z₁ := ZFlag (path i.castSucc)
    let ec := (WLI i).parameterEvaluation (splitStage_levi_preservesBracket (wall i)) (WIχL v i) Z₁
    let ec' := (WRI i).parameterEvaluation (splitStage_levi_preservesBracket (wall i)) (WIχR v i)
      (ZFlag (path i.succ))
    let T₁ := zeroSignWallCircleHom (wall i) hWallEq hWallDistinct
    let j₁ := zeroSignFlagWallRankOneLieHom (wall i) hWallEq hWallDistinct
    let d₁ := coordinateTangentMap ω (diagonalLaurentTangent (0 : Fin 1))
    have hFineRestriction := zeroSignRestriction_factors_splitCompact (WL i)
    let sFine := Classical.choose hFineRestriction
    have hsFine := Classical.choose_spec hFineRestriction
    have hsWall :
        (sFine.comp (fWL i)).comp (lemma47SplitCompactComplexRestriction (wall i)) =
          zeroSignRestriction r := by
      rw [BialgHom.comp_assoc, hfWL i, hsFine]
    let b₁ := (zeroSignPointOfSubset (zeroSignWallActiveAxes p q)).comp sFine.toAlgHom
    have hb₁ : (T₁ (-1)).ofConv = b₁.comp (fWL i).toAlgHom := by
      change zeroSignWallCirclePoint (wall i) hWallEq hWallDistinct (-1) = _
      exact zeroSignWallCirclePoint_neg_one (wall i) (sFine.comp (fWL i))
        hsWall hWallEq hWallDistinct
    have hTangentSpan :
        (WLI i).parabolicData.parabolic.toSubmodule ⊔
          (lemma47SplitLeviPair (wall i)).inclusion.range.toSubmodule = ⊤ :=
      zeroSignStage_tangent_span (wall i) (lemma47OriginalSplitParabolicLie r (WL i))
        (splitStage_fine_le_coarse (WL i) (wall i) (hLeftRef i))
        (lemma47_original_parabolic_compact_tangent_span r (WL i))
    have hLeft : wₓ (WL i) p < wₓ (WL i) q :=
      (hLiftOrder (path i.castSucc).val p q).mp hleft
    have hRight : wₓ (WR i) q < wₓ (WR i) p :=
      (hLiftOrder (path i.succ).val q p).mp hr
    let coroot := zeroSignFlagStageCoroot (WL i) (wall i) p q
    let u₀ := (wₓ (xRay v) q - wₓ (xRay v) p) /
      (if Sum.elim id id p = Sum.elim id id q then (2 : ℝ) else 1)
    have hu₀ : 1 < u₀ := by
      have hRootParameter := hWallParameter v i p q hLeft hRight
      dsimp only [u₀]
      split_ifs with hh
      · exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa using hRootParameter.2 hh)
      · simpa only [div_one] using hRootParameter.1
    have hξ : (WIχL v i).differential coroot = (u₀ : ℂ) :=
      splitStageInnerParameter_coroot_signed_difference (WL i) (wall i) (fWL i) (hfWL i)
        (hBFlag (path i.castSucc)) (φ v (path i.castSucc)) (hφOdd v _)
        (xRay v) (fun k ↦ by rw [hφAxis, hxAxis]) p q
    have hUnderlying (k : Fin r ⊕ Fin r) :
        Sum.elim id id (axis k) = centralSplitAxis s hs (Sum.elim id id k) := by
      cases k <;> rfl
    have hPlaneAxis
        (hpLine : s ≤ (Sum.elim id id (axis p)).val)
        (hqLine : s ≤ (Sum.elim id id (axis q)).val)
        (k : OrdinaryInduction.LinearLeviPlaneIndices (Fib)) (l : Fib k.val) :
        l.val ≠ Sum.elim id id p ∧ l.val ≠ Sum.elim id id q := by
      have hk : k.val.val < s := (centralLinearLevi_plane_iff s hs k.val).mp k.property
      constructor
      · intro heq
        have hh := l.property
        rw [heq, ← hUnderlying p] at hh
        exact (not_lt_of_ge hpLine) (hh.symm ▸ hk)
      · intro heq
        have hh := l.property
        rw [heq, ← hUnderlying q] at hh
        exact (not_lt_of_ge hqLine) (hh.symm ▸ hk)
    have hTwoLineCorootAction
        (hpLine : s ≤ (Sum.elim id id (axis p)).val) (hqLine : s ≤ (Sum.elim id id (axis q)).val) :
        ∀ z, Z₁.action ((WLI i).parabolicData.projection coroot) z = 0 := by
      checked_auxiliary =>
        let Hf := (WLI i).parabolicData.projection coroot
        let H₀ := jₓ (lemma47AssociatedLeviLieMap x.val (WL i)
          (hSameBlocks (path i.castSucc)) Hf)
        have hPr (a b : Fin r ⊕ Fin r) :
            (centralRealSplitCoordinates s hs H₀.val).val a b =
              if wₓ (WL i) a = wₓ (WL i) b then
                (symplecticComplexification (I := Fin r) coroot.val.val).val a b else 0 := by
          dsimp only [H₀]
          rw [hjₓ, centralOrdinaryFramePoint_adjoint]
          exact lemma47OriginalSplitLeviProjection_entry r (WL i) (splitStageToFine (WL i) (wall i) coroot) a b
        have hPlane (k : OrdinaryInduction.LinearLeviPlaneIndices (Fib)) :
            OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (Pℓ) (coords) k H₀ = 0 := by
          rw [centralLinearLevi_plane_matrix s hs hp η hη hlen hform]
          let ix := (coords).planeIndex k
          have hz : (centralRealSplitCoordinates s hs H₀.val).val.submatrix
              (fun i ↦ Sum.inl (ix i).val) (fun i ↦ Sum.inl (ix i).val) = 0 := by
            ext a b
            rw [Matrix.submatrix_apply, hPr]
            split
            · exact zeroSignFlagStageCoroot_entry_eq_zero_of_away (WL i) (wall i)
                p q (.inl (ix a).val) (.inl (ix b).val)
                (hPlaneAxis hpLine hqLine k (ix b)).1 (hPlaneAxis hpLine hqLine k (ix b)).2
            · rfl
          rw [hz, map_zero]
        intro z
        change Z.action H₀ z = 0
        exact (LinearMap.congr_fun (Z₀.action_eq_zero_of_plane_projections H₀ hPlane) z).trans
          (LinearMap.zero_apply z)
    let b₀ := κ (path i.castSucc) b₁
    let σ := b₀ (centralOrdinarySubsetSign s hs S : O)
    let parity : ℤ := if σ = 1 then 0 else 1
    have hParityValue : (-1 : ℂ) ^ parity = σ := by
      have hσ : σ ^ 2 = 1 := by
        dsimp only [σ]
        rw [← map_pow, centralOrdinarySubsetSign_square, map_one]
      rcases sq_eq_one_iff.mp hσ with h | h
      · change (-1 : ℂ) ^ (if σ = 1 then (0 : ℤ) else 1) = σ
        rw [if_pos h, zpow_zero, h]
      · have hn : σ ≠ 1 := h.trans_ne (by norm_num)
        change (-1 : ℂ) ^ (if σ = 1 then (0 : ℤ) else 1) = σ
        rw [if_neg hn, zpow_one, h]
    have hParityCases : parity = 0 ∨ parity = 1 := by
      dsimp only [parity]
      split <;> simp
    let activeAxes := zeroSignWallActiveAxes p q
    let splitPoint := WithConv.toConv (b₁.comp (rFlag (path i.castSucc)).toAlgHom)
    have hSplitPointDiagonal : (compactComplexDefiningMatrix r).map splitPoint.ofConv =
        Matrix.diagonal (fun j : Fin r ⊕ Fin r ↦
          if Sum.elim id id j ∈ activeAxes then (-1 : ℂ) else 1) := by
      change (lemma47SplitCompactPointsEquiv (WL i) b₁).val = _
      exact zeroSignWallSignPoint_matrix (WL i) sFine hsFine activeAxes
    have hSplitPointFrame : centralOrdinaryFramePoint hs * splitPoint =
        WithConv.toConv (b₀.comp (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom) *
          centralOrdinaryFramePoint hs := by
      checked_auxiliary =>
        rw [← hOrdinaryRestriction]
        exact hκFlag (path i.castSucc) b₁
    have hSpectatorPlane
        (hp : s ≤ (Sum.elim id id (axis p)).val) (hq : s ≤ (Sum.elim id id (axis q)).val)
        (k : OrdinaryInduction.LinearLeviPlaneIndices (Fib)) :
        RealPlane.planeOrthogonalGenericMatrix.map (b₀.comp ((coords).compact k).toAlgHom) = 1 := by
      checked_auxiliary =>
        have hAxis (l : Fib k.val) : l.val ∉ activeAxes := by
          simpa only [activeAxes, zeroSignWallActiveAxes, Finset.mem_insert, Finset.mem_singleton, not_or] using
            (hPlaneAxis hp hq k l)
        have hb := planeRay_sign_frame_fibre_identity hs activeAxes splitPoint b₀
          hSplitPointFrame hSplitPointDiagonal k.val hAxis
        have he : (((coords).matrix k.val).map
            (Algebra.TensorProduct.includeRight : centralOriginalOrdinaryCompactCoordinateAlgebra s hs →ₐ[ℝ] O)).map b₀ = 1 := by
          change ((centralOrdinaryRealFiberCoefficient s hs k.val).map _).map b₀ = 1
          exact (congrArg (fun M ↦ M.map b₀)
            (centralOrdinaryComplexFiberCoefficient_baseChange s hs k.val).symm).trans hb
        exact planeRay_planePoint_identity Fib (coords) k b₀ he
    have hOrdinaryParity
        (hp : s ≤ (Sum.elim id id (axis p)).val) (hq : s ≤ (Sum.elim id id (axis q)).val)
        (z : Z.V) : atPoint b₀ Z.coaction z = σ • z := by
      checked_auxiliary =>
        exact Z₀.atPoint_eq_smul_of_identity_on_planes
          (fun _ ↦ by decide) b₀ (hSpectatorPlane hp hq) z
    have hTwoLineParity
        (hp : s ≤ (Sum.elim id id (axis p)).val) (hq : s ≤ (Sum.elim id id (axis q)).val) :
        ∀ z, atPoint b₁ Z₁.coaction z = (-1 : ℂ) ^ parity • z := by
      intro z
      obtain ⟨w, rfl⟩ := (UFlag (path i.castSucc)).surjective z
      exact (hUFlag (path i.castSucc) b₁ w).symm.trans
        ((congrArg (UFlag (path i.castSucc)) ((hOrdinaryParity hp hq w).trans
          (congrArg (fun a : ℂ ↦ a • w) hParityValue.symm))).trans
          (map_smul (UFlag (path i.castSucc)) _ w))
    have hTwoLineSeparating
        (hp : s ≤ (Sum.elim id id (axis p)).val) (hq : s ≤ (Sum.elim id id (axis q)).val) :
        AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (wall i)) :=
      planeRay_twoLine_separating hs (row (times i)) (Sum.elim id id (axis p))
        (Sum.elim id id (axis q)) hp hq (signedFlagWall_absolute_blocks hpq he hsupport).2
    by_cases hBoth : s ≤ (Sum.elim id id (axis p)).val ∧ s ≤ (Sum.elim id id (axis q)).val
    · checked_auxiliary =>
        have hp := hBoth.1
        have hq := hBoth.2
        have hSingleton (a : Fin r ⊕ Fin r) (ha : s ≤ (Sum.elim id id (axis a)).val)
            (b : Fin r ⊕ Fin r) (hb : wₓ (WL i) b = wₓ (WL i) a) : b = a := by
          apply hLineFibre a b ha
          apply (path i.castSucc).property
          exact (hL b).trans (hb.trans (hL a).symm)
        have hPos : 1 < ((WIχL v i).differential coroot).re := by
          rw [hξ, Complex.ofReal_re]
          exact hu₀
        have hLineScalarExists := hNormalizingLine p q hLeft hWallEq hRight
          (hSingleton p hp) (hSingleton q hq) (fun a b he hab ↦ hTwoLineRoot hp hq a b hab he)
          hPos b₁ parity hb₁ hParityCases (hTwoLineParity hp hq)
        refine Exists.elim hLineScalarExists fun scalar hScalar ↦ ?_
        let fL := flagFibre (path i.castSucc)
        let fR := flagFibre (path i.succ)
        let eR := fL.symm.toLinearMap.comp (fR.toLinearMap.comp ec')
        let e' : Y.V →ₗ[ℂ] Z₁.V := scalar⁻¹ • eR
        unfold injectiveOnType wallInjective
        have hDifferential := splitStage_upperTriangular_evaluation_singleRoot
          (WL i) (wall i) (fWL i) (hfWL i) (hBFlag (path i.castSucc)) hLeft hWallEq
          (fun a b he hab ↦ hTwoLineRoot hp hq a b hab he)
          (φ v (path i.castSucc)) Z₁ (u₀ : ℂ) hξ (hTwoLineCorootAction hp hq)
        refine (WLI i).parameterEvaluation_rankOneFactor_injective
          (splitStage_levi_preservesBracket (wall i)) (WIχL v i) Z₁ rfl (hTwoLineSeparating hp hq) hTangentSpan
          T₁ (hTwoLineCompact hp hq) b₁ hb₁ parity hParityCases (hTwoLineParity hp hq) j₁ d₁
          (zeroSignWallCircleCoordinate_tangent (wall i) hWallEq hWallDistinct)
          u₀ hu₀ dτ hDifferential hCircleWeights.1 ?_ Fwall e' ?_
        · intro k x hx z
          exact (congrArg (fun q : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (wall i)) →ₐ[ℂ] ℂ ↦
            atPoint q dτ x) (zeroSignWallCircleCoordinate_evaluation (wall i) hWallEq hWallDistinct z)).symm.trans
            (hCircleWeights.2 k x hx z)
        · intro x hx
          have hNorm : eR (PairModule.linearMap Fwall x) = scalar • ec x := by
            apply fL.injective
            exact (fL.apply_symm_apply _).trans ((hScalar.2 x hx).trans (fL.map_smul scalar (ec x)).symm)
          change scalar⁻¹ • eR (PairModule.linearMap Fwall x) = ec x
          rw [hNorm, smul_smul, inv_mul_cancel₀ hScalar.1, one_smul]
    · have hThree : Fintype.card (lemma47SplitFibre (wall i) (wₓ (wall i) p)) = 3 := by
        rw [hActiveCard]
        rcases hMovingLine with hp | hq
        · have hq' := lt_of_not_ge (fun hq ↦ hBoth ⟨hp, hq⟩)
          rw [if_neg (not_lt_of_ge hp), if_pos hq']
        · have hp' := lt_of_not_ge (fun hp ↦ hBoth ⟨hp, hq⟩)
          rw [if_pos hp', if_neg (not_lt_of_ge hq)]
      have hn : wₓ (wall i) p ≠ 0 :=
        hActiveNonzero (fun he ↦ (by decide : (3 : ℕ) ≠ 2) (hThree.symm.trans (hEndCard he)))
      let ePlane := centralLinearLeviPlaneEquiv s hs hp hlen
      let R₀ := Z₀.reindex ePlane
      let ell := R₀.basis.coord (fun _ ↦ (true, 0))
      let cOrd := corestrictRationalComodule
        (centralOriginalOrdinaryComplexRestriction s hs).toCoalgHom τ.action
      let Af := ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r
      let Cw := ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (wall i)
      let α (z : WithConv (Af →ₐ[ℂ] ℂ)) := atPoint z.ofConv τ.action
      let eLeft := κ (path i.castSucc)
      let finePoint (b : O →ₐ[ℂ] ℂ) : WithConv (Af →ₐ[ℂ] ℂ) :=
        WithConv.toConv ((eLeft.symm b).comp (rFlag (path i.castSucc)).toAlgHom)
      let ordPoint (b : O →ₐ[ℂ] ℂ) : WithConv (Af →ₐ[ℂ] ℂ) :=
        WithConv.toConv (b.comp (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom)
      have hPoint (b : O →ₐ[ℂ] ℂ) : k⁻¹ * ordPoint b = finePoint b * k⁻¹ := by
        checked_auxiliary =>
          have he : k * finePoint b = ordPoint b * k := by
            simpa only [finePoint, ordPoint, eLeft, Equiv.apply_symm_apply, r₀, hOrdinaryRestriction]
              using hκFlag (path i.castSucc) (eLeft.symm b)
          exact planeRay_inverse_conjugacy (W := WithConv (Af →ₐ[ℂ] ℂ))
            (k := k) (x := finePoint b) (y := ordPoint b) he
      letI := dτ
      letI := X.coaction
      letI := cOrd
      letI := Z.coaction
      have hFinePoint (b : O →ₐ[ℂ] ℂ) (z : Fin τ.dim → ℂ) :
          atPoint ((eLeft.symm b).comp (fWL i).toAlgHom) dτ z = α (finePoint b) z := by
        checked_auxiliary =>
          rw [pairCoordinate_corestrict_atPoint, AlgHom.comp_assoc, show (fWL i).toAlgHom.comp
            (lemma47SplitCompactComplexRestriction (wall i)).toAlgHom =
              (rFlag (path i.castSucc)).toAlgHom from congrArg BialgHom.toAlgHom (hfWL i)] <;> rfl
      have hFrameAction (b : O →ₐ[ℂ] ℂ) (z : Fin τ.dim → ℂ) :
          α k⁻¹ (atPoint b cOrd z) = α (finePoint b) (α k⁻¹ z) := by
        checked_auxiliary =>
          rw [pairCoordinate_corestrict_atPoint]
          exact (atPoint_convMul τ.action k⁻¹ (ordPoint b) z).symm.trans
            ((congrArg (fun g ↦ α g z) (hPoint b)).trans (atPoint_convMul τ.action (finePoint b) k⁻¹ z))
      have hFrameInv (z : Fin τ.dim → ℂ) : α k⁻¹ (α k z) = z := by
        checked_auxiliary =>
          change atPoint (k⁻¹).ofConv τ.action (atPoint k.ofConv τ.action z) = z
          rw [← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
      let uf : Z.V ≃ₗ[ℂ] Z₁.V := UFlag (path i.castSucc)
      let eval₁ (f : TauCeti.Comodule.Hom ℂ Cw (Fin τ.dim → ℂ) X.V) :
          (Fin τ.dim → ℂ) →ₗ[ℂ] Z₁.V := ec.comp f.toLinearMap
      let eval (f : TauCeti.Comodule.Hom ℂ Cw (Fin τ.dim → ℂ) X.V) :
          (Fin τ.dim → ℂ) →ₗ[ℂ] Z.V := uf.symm.toLinearMap.comp (eval₁ f)
      proof_checkpoint "evaluation on the flag"
      have hEvalPoint (f : TauCeti.Comodule.Hom ℂ Cw (Fin τ.dim → ℂ) X.V)
          (b : O →ₐ[ℂ] ℂ) (z : Fin τ.dim → ℂ) :
          eval f (α (finePoint b) z) = atPoint b Z.coaction (eval f z) := by
        let q := eLeft.symm b
        let p₀ := q.comp (fWL i).toAlgHom
        have hEval : eval₁ f (atPoint p₀ dτ z) = atPoint q Z₁.coaction (eval₁ f z) :=
          planeRay_compactMap_eval_atPoint dτ (WLI i)
            (splitStage_levi_preservesBracket (wall i)) (WIχL v i) Z₁ rfl q f z
        proof_checkpoint "pulling back the compact action"
        exact planeRay_pullback_evaluation uf (eval₁ f) (atPoint p₀ dτ z) (α (finePoint b) z) z
          (fun p : O →ₐ[ℂ] ℂ ↦ atPoint p Z.coaction) (atPoint q Z₁.coaction) (eLeft q) b
          (hFinePoint b z) (eLeft.apply_symm_apply b) hEval (hUFlag (path i.castSucc) q)
      proof_checkpoint "hOrdMap"
      have hOrdMap :
          ∃ transportMap : TauCeti.Comodule.Hom ℂ Cw (Fin τ.dim → ℂ) X.V →
              TauCeti.Comodule.Hom ℂ O (Fin τ.dim → ℂ) Z.V,
            ∀ f z, transportMap f z = eval f (α k⁻¹ z) := by
        exact planeRay_compactFamily_from_points hO cOrd Z.coaction
          (fun f ↦ (eval f).comp (α k⁻¹)) (fun f b z ↦
            (congrArg (eval f) (hFrameAction b z)).trans (hEvalPoint f b (α k⁻¹ z)))
      obtain ⟨toOrd, hToOrd⟩ := hOrdMap
      proof_checkpoint "hEvalZero"
      have hEvalZero (f : TauCeti.Comodule.Hom ℂ Cw (Fin τ.dim → ℂ) X.V)
          (hf : toOrd f = 0) : f = 0 := by
        refine planeRay_compactMap_eval_zero_of_surjective dτ (WLI i)
          (splitStage_levi_preservesBracket (wall i)) (WIχL v i) Z₁ hTangentSpan
          (α k⁻¹) (fun z ↦ ⟨α k z, hFrameInv z⟩) f ?_
        intro z
        have hz : toOrd f z = 0 :=
          congrArg (fun j : TauCeti.Comodule.Hom ℂ O (Fin τ.dim → ℂ) Z.V ↦ j z) hf
        exact planeRay_injective_fibre_zero uf (eval₁ f (α k⁻¹ z)) ((hToOrd f z).symm.trans hz)
      proof_checkpoint "hPlaneDegreeTwoDetects"
      have hPlaneDegreeTwoDetects
          (f : TauCeti.Comodule.Hom ℂ Cw (Fin τ.dim → ℂ) X.V)
          (l : Fin s) (b : O →ₐ[ℂ] ℂ)
          (hb : ∀ j : Fin s, b.comp
            (centralOrdinaryPlaneIsotropicCoordinate s hs (centralOrdinaryPairedAxis s hs j) j.isLt).toAlgHom =
              RealPlane.planeOrthogonalDiagonalPoint (centralOrdinarySinglePlaneDiagonal j l))
          (hline : ∀ q : L, b (centralOrdinaryLineCharacter s hs q : O) = 1)
          (hz : ∀ z, α (finePoint b) z = (4 : ℂ) • z → ell (eval f z) = 0) : f = 0 := by
        exact hEvalZero f (centralOrdinaryExteriorInducing_eq_zero_of_planeDegreeTwo
          hs S R₀ τ hτ l b hb hline (toOrd f)
          (planeRay_transport_weight_vanishing (atPoint b cOrd) (α (finePoint b))
            (α k⁻¹) (eval f) (toOrd f).toLinearMap ell 4 (hFrameAction b) (hToOrd f) hz))
      proof_checkpoint "hPairedAxis"
      have hPairedAxis :
          ∃ k₀ : Fin s, Sum.elim id id (axis p) = centralOrdinaryPairedAxis s hs k₀ ∨
            Sum.elim id id (axis q) = centralOrdinaryPairedAxis s hs k₀ := by
        by_cases hpLine : s ≤ (Sum.elim id id (axis p)).val
        · have hqPlane := Nat.lt_of_not_ge (fun hqLine ↦ hBoth ⟨hpLine, hqLine⟩)
          exact ⟨⟨(Sum.elim id id (axis q)).val, hqPlane⟩, Or.inr (Fin.ext rfl)⟩
        · exact ⟨⟨(Sum.elim id id (axis p)).val, Nat.lt_of_not_ge hpLine⟩, Or.inl (Fin.ext rfl)⟩
      refine Exists.elim hPairedAxis fun k₀ hk₀ ↦ ?_
      have hCircleBound := centralOrdinaryCompact_exists_singlePlanePoint hs k₀
        (Units.mk0 2 (by norm_num))
      refine Exists.elim hCircleBound fun b hCircle ↦ ?_
      have hb := hCircle.1
      have hLines := hCircle.2.1
      have hDet := hCircle.2.2.1
      have hOther := hCircle.2.2.2
      have hb₀ (j : Fin s) : b.comp
          (centralOrdinaryPlaneIsotropicCoordinate s hs (centralOrdinaryPairedAxis s hs j) j.isLt).toAlgHom =
            RealPlane.planeOrthogonalDiagonalPoint (centralOrdinarySinglePlaneDiagonal j k₀) := by
        simpa only [centralOrdinarySinglePlaneDiagonal] using hb j
      let y := eLeft.symm b
      let xWall := y.comp (fWL i).toAlgHom
      have hy : κ (path i.castSucc) y = b := eLeft.apply_symm_apply b
      have hWallPoint (u : Fin τ.dim → ℂ) : atPoint xWall dτ u = α (finePoint b) u :=
        hFinePoint b u
      let U := {u : Fin τ.dim → ℂ | ∃ z : ℤ, |z| ≤ 2 ∧ atPoint b cOrd u = (2 : ℂ) ^ z • u}
      let V := {u : Fin τ.dim → ℂ | ∃ z : ℤ, |z| ≤ 2 ∧ atPoint xWall dτ u = (2 : ℂ) ^ z • u}
      have hU : Submodule.span ℂ U = ⊤ :=
        centralOrdinaryExterior_singlePlaneSpan hs τ hτ k₀ b hb₀ hLines
      have hMap : (Submodule.span ℂ U).map (α k⁻¹) ≤ Submodule.span ℂ V := by
        checked_auxiliary =>
          apply Submodule.map_le_iff_le_comap.mpr
          apply Submodule.span_le.mpr
          rintro u ⟨z, hz, hu⟩
          apply Submodule.subset_span
          refine ⟨z, hz, ?_⟩
          change atPoint xWall dτ (α k⁻¹ u) = (2 : ℂ) ^ z • α k⁻¹ u
          rw [hWallPoint, ← hFrameAction, hu, map_smul]
      have hSurj : Function.Surjective (α k⁻¹) := fun u ↦ ⟨α k u, hFrameInv u⟩
      have hV : Submodule.span ℂ V = ⊤ := by
        checked_auxiliary =>
          rw [hU, Submodule.map_top, LinearMap.range_eq_top.mpr hSurj] at hMap
          exact top_unique hMap
      have hFrame :
          y.comp (((compactTransport (path i.castSucc)).toBialgHom).toAlgHom.comp
            eFrame.toBialgHom.toAlgHom) = b := hy
      have hPlaneScalarExists :
          ∃ a : ℂ, a ≠ 0 ∧
            ∀ (f : TauCeti.Comodule.Hom ℂ Cw (Fin τ.dim → ℂ) X.V) u,
              atPoint xWall dτ u = (4 : ℂ) • u →
                flagFibre (path i.succ) (ec' (PairModule.linearMap Fwall (f u))) =
                  a • flagFibre (path i.castSucc) (ec (f u)) := by
        checked_auxiliary =>
          exact hNormalizingPlane p q hLeft hRight hn hActiveClass hThree
            hRelativeRoots k₀ hk₀ y (by simpa only [hFrame] using hb₀)
            (by simpa only [hFrame] using hLines) (by simpa only [hFrame] using hDet)
            (by simpa only [hFrame] using hOther) dτ hV
      checked_auxiliary =>
        refine Exists.elim hPlaneScalarExists fun a hScalar ↦ ?_
        have ha := hScalar.1
        have hNormalize := hScalar.2
        unfold injectiveOnType wallInjective
        change ∀ f g : TauCeti.Comodule.Hom ℂ Cw (Fin τ.dim → ℂ) X.V,
          (∀ u, PairModule.linearMap Fwall (f u) = PairModule.linearMap Fwall (g u)) → f = g
        intro f g hfg
        let fg : TauCeti.Comodule.Hom ℂ Cw (Fin τ.dim → ℂ) X.V :=
          ⟨f.toLinearMap - g.toLinearMap, by
            change (f.toLinearMap - g.toLinearMap).rTensor Cw ∘ₗ _ = _
            rw [LinearMap.rTensor_sub, LinearMap.sub_comp, LinearMap.comp_sub]
            exact congrArg₂ (· - ·) f.map_coact g.map_coact⟩
        suffices h : fg = 0 by
          apply TauCeti.Comodule.Hom.ext
          intro u
          have hu := congrArg (fun k : TauCeti.Comodule.Hom ℂ Cw (Fin τ.dim → ℂ) X.V ↦ k u) h
          change f u - g u = 0 at hu
          exact sub_eq_zero.mp hu
        apply hPlaneDegreeTwoDetects fg k₀ b hb₀ hLines
        intro u hu
        have hu' : atPoint xWall dτ u = (4 : ℂ) • u := (hWallPoint u).trans hu
        let fL := flagFibre (path i.castSucc)
        let fR := flagFibre (path i.succ)
        have hs : a • fL (ec (f u)) = a • fL (ec (g u)) :=
          (hNormalize f u hu').symm.trans
            ((congrArg (fun y : Y.V ↦ fR (ec' y)) (hfg u)).trans (hNormalize g u hu'))
        have he := smul_right_injective ZSplit.V ha hs
        change ell (fL (ec (f u - g u))) = 0
        have hv : fL (ec (f u - g u)) = 0 :=
          (congrArg fL (map_sub ec _ _)).trans ((map_sub fL _ _).trans (sub_eq_zero.mpr he))
        exact (congrArg ell hv).trans (map_zero ell)
  proof_checkpoint "hLocal"
  have hLocal (τ : CompactType (compactSymplecticCoordinateAlgebra r))
      (hτ : ExteriorTensorDetInverseEmbedding τ) (v : SignDeformationRay) (i : Fin l) :
      Function.Injective (signMultiplicityMap τ (adjacent v i)) := by
    checked_auxiliary =>
      have hWallOnType := hWallLocal τ hτ v i
      refine Exists.elim hWallOnType fun F hF ↦ ?_
      have hLift := hF.1
      have hin := hF.2
      have hEval : (WOut i).parameterEvaluation (P₀).preservesBracket (Wχ i) (WIRight v i) ∘ₗ
          PairModule.linearMap (adjacent v i ≫ (eWR v i).hom) =
          PairModule.linearMap F ∘ₗ ((WOut i).parameterEvaluation (P₀).preservesBracket (Wχ i)
            (WILeft v i) ∘ₗ PairModule.linearMap (eWL v i).hom) := by
        apply LinearMap.ext
        intro z
        have he := LinearMap.congr_fun (congrArg PairModule.linearMap hLift) z
        have hn := (WOut i).parameterEvaluation_map (P₀).preservesBracket (Wχ i) (WILeft v i) F
        exact (congrArg ((WOut i).parameterEvaluation (P₀).preservesBracket (Wχ i) (WIRight v i)) he).trans
          (LinearMap.congr_fun hn (PairModule.linearMap (eWL v i).hom z))
      have hpost := (WOut i).parameterEvaluation_staged_multiplicity_injective
        (P₀).preservesBracket (Wχ i) (WILeft v i)
        (lemma47_original_parabolic_compact_tangent_span r (wall i)) rfl (eWL v i) (eWR v i)
        F (adjacent v i) hEval τ.action hin
      let E := pointHomEquiv (compactCoordinateAlgebraicPointsSeparate r) τ.action
        (XFlag v (path i.castSucc)).coaction
      intro f g heq
      apply E.symm.injective
      apply hpost
      intro x
      exact DFunLike.congr_fun heq x
  let a (v : SignDeformationRay) : S_pos v ⟶ S_neg v := (eStart v).hom ≫
    KS.operator v first (path (Fin.last l)) (hLong v) ≫ (eEnd v).inv
  let NL := lemma47SplitNormalizedData cL
  let χL (v : SignDeformationRay) := zeroPrincipalStageParameter cL (φL v)
  let ML := splitStageNormalizedData (grading first) cL fL hfL (hBFlag first)
  let ξL := splitStageInnerParameter (grading first) cL fL hfL (hBFlag first)
    (zeroPrincipalStageParameter (grading first) (fun _ ↦ 0))
  let TL := (ML.parameterFunctor ξL (splitStage_levi_preservesBracket cL)).obj ZStart
  let FL (v : SignDeformationRay) := NL.parameterFunctor (χL v) (P₀).preservesBracket
  choose eL heL using hStagesL
  have hTemperedDecomposition :=
    mixedSplitStage_tempered_decomposition hs hp η hη hlen hform J hJ Z S Z₀ x hx
      eFrame hConj jₓ hjₓ hiₓ hAdjₓ hBₓ (grading first) cL (hSameBlocks first)
      (compactTransport first).toBialgHom (hCompactTransport first) hRefineL fL hfL (hBFlag first)
  obtain ⟨nFactors, temperedFactors, bL, hbL, hTempered, ⟨eT⟩⟩ := hTemperedDecomposition
  let U (v : SignDeformationRay) (i : Fin nFactors) := (FL v).obj (temperedFactors i)
  have inducedLimit (v : SignDeformationRay) :=
    NL.parameterFunctor_tempered_bilimit (χL v) (P₀).preservesBracket bL (Classical.choice hbL)
  let diagram {W : Fin nFactors → PairModule.{0} (P₀).algebraicPair} {B : Bicone W} (_ : B.IsBilimit) := B
  let B (v : SignDeformationRay) : Bicone (U v) := diagram (inducedLimit v)
  let eStage (v : SignDeformationRay) : S_pos v ≅ (B v).pt :=
    eStart v ≪≫ eL v ≪≫ (FL v).mapIso eT
  have hB : (B v₀).IsBilimit := inducedLimit v₀
  choose dFibre hdFibre heFibre using fun (v : SignDeformationRay) (i : Fin nFactors) ↦
    splitFlag_compactEquiv cL (temperedFactors i) (χL v₀) (χL v) rfl rfl
  have hFibre (v : SignDeformationRay) (i : Fin nFactors) :
      letI := (U v₀ i).coaction
      letI := (U v i).coaction
      ∃ u : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
        (U v₀ i).V (U v i).V, Function.Bijective u := ⟨dFibre v i, hdFibre v i⟩
  have hFineOpposite (p q : Fin r ⊕ Fin r) :
      wₓ (grading (path (Fin.last l))) p < wₓ (grading (path (Fin.last l))) q ↔
        wₓ (grading first) q < wₓ (grading first) p := by
    have hneg (i : Fin r ⊕ Fin r) : wₓ (-x).val i = -wₓ x.val i := by cases i <;> rfl
    rw [hLastGrading, hFirstGrading, hneg, hneg, neg_lt_neg_iff]
  -- Use the same summand inclusion before and after the two stage isomorphisms.
  have hStageMaps {D₁ D₂ : Type 1} [Category.{0} D₁] [Category.{0} D₂]
      (R : D₁ ⥤ D₂) {W₀ W₁ W₂ : D₁} (f : W₀ ⟶ W₂) (t : W₁ ≅ W₂)
      {A₁ A₂ A₃ A₄ : D₂} (e : A₂ ≅ R.obj W₁) (p : A₁ ≅ A₂)
      (g : A₂ ⟶ A₃) (q : A₄ ≅ A₃) :
      let i := R.map f
      let s := p ≪≫ e ≪≫ R.mapIso t
      let b := p.hom ≫ g ≫ q.inv
      (i ≫ s.inv ≫ b = (R.map (f ≫ t.inv) ≫ e.inv ≫ g) ≫ q.inv) ∧
      ((i ≫ s.inv ≫ b) ≫ q.hom = ((i ≫ s.inv) ≫ p.hom) ≫ g) ∧
      ((i ≫ s.inv) ≫ p.hom = R.map (f ≫ t.inv) ≫ e.inv) := by
    intro i s b
    refine ⟨?_, ?_, ?_⟩ <;> simp only [i, s, b, Iso.trans_inv, Functor.mapIso_inv, Functor.map_comp,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hSummand (v : SignDeformationRay) (i : Fin nFactors) :=
    hStageMaps (FL v) (bL.ι i) eT (eL v) (eStart v)
      (KS.operator v first (path (Fin.last l)) (hLong v)) (eEnd v)
  have hPositive (v : SignDeformationRay) (i : Fin nFactors) :
      SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData r)
        ((B v).ι i ≫ (eStage v).inv ≫ a v) := by
    let j := (eEnd v).inv
    have hj := PairModule.injective_of_mono (eEnd v).inv
    have h := hKSPositive v first (path (Fin.last l)) (hLong v) cL
      hRefineL hFineOpposite (fun p q ↦ (horder v p q).symm)
      fL hfL (hBFlag first) (φL v)
      (zeroSignRay_outerExponent_odd h v.val hcutPos) (hφL v)
      (eL v) (heL v) bL (Classical.choice hbL) hTempered eT i
    have he : (B v).ι i ≫ (eStage v).inv ≫ a v =
        ((FL v).map (bL.ι i ≫ eT.inv) ≫ (eL v).inv ≫
          KS.operator v first (path (Fin.last l)) (hLong v)) ≫ j := (hSummand v i).1
    exact Eq.mpr (congrArg (fun f : U v i ⟶ S_neg v ↦
      SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData r) f) he)
        (h.comp_injective j hj)
  let mult (κ : CompactType (compactSymplecticCoordinateAlgebra r))
      {X Y : PairModule.{0} (P₀).algebraicPair} (f : X ⟶ Y) :=
    signMultiplicityMap κ f
  let evFlag (v : SignDeformationRay) (c : Flag) :=
    (NFlag c).parameterEvaluation (P₀).preservesBracket
      (zeroPrincipalStageParameter (grading c) (φ v c)) (ZFlag c)
  choose jFlag hjFlag heFlag using fun (v : SignDeformationRay) (c : Flag) ↦
    splitFlag_compactEquiv (grading c) (ZFlag c)
      (zeroPrincipalStageParameter (grading c) (φ v c))
      (zeroPrincipalStageParameter (grading c) (φ v₀ c)) rfl rfl
  let fibreHom (A B : PairModule.{0} (P₀).algebraicPair) :=
    letI := A.coaction
    letI := B.coaction
    TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) A.V B.V
  let fibreComp (A B C : PairModule.{0} (P₀).algebraicPair)
      (g : fibreHom B C) (f : fibreHom A B) : fibreHom A C :=
    letI := A.coaction
    letI := B.coaction
    letI := C.coaction
    TauCeti.Comodule.Hom.comp g f
  let fibreLinear (A B : PairModule.{0} (P₀).algebraicPair)
      (f : fibreHom A B) : A.V →ₗ[ℂ] B.V :=
    letI := A.coaction
    letI := B.coaction
    TauCeti.Comodule.Hom.toLinearMap f
  have fibreNatural (A B : PairModule.{0} (P₀).algebraicPair) (f : fibreHom A B) :
      (fibreLinear A B f).rTensor _ ∘ₗ A.coact = B.coact ∘ₗ fibreLinear A B f := by
    letI := A.coaction
    letI := B.coaction
    exact TauCeti.Comodule.Hom.map_coact f
  have hCancelFlag (W : PairModule.{0} (P₀).algebraicPair) :
      letI := W.coaction
      letI := (XFlag v₀ first).coaction
      ∀ f g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
          W.V (XFlag v₀ first).V,
        (∀ u, evFlag v₀ first (f u) = evFlag v₀ first (g u)) → f = g :=
    (NFlag first).innerEvaluation_cancel_compact (P₀).preservesBracket
      (zeroPrincipalStageParameter (grading first) (φ v₀ first)) ZStart
      (lemma47_original_parabolic_compact_tangent_span r (grading first)) W.coaction
  proof_checkpoint "hSelectedStage"
  have hSelectedStage :
      ∃ (D₀ : MovingSignSelectedLong S_pos S_neg δ)
        (dS : ∀ v, fibreHom (D₀.source v₀) (D₀.source v))
        (eDest : ∀ v, D₀.target v ≅ XFlag v (path (Fin.last l))),
        (∀ v, Function.Bijective (dS v)) ∧
        (∀ v, D₀.long v ≫ (eDest v).hom =
          (D₀.inclusion v ≫ (eStart v).hom) ≫ KS.operator v first (path (Fin.last l)) (hLong v)) ∧
        (∀ v u, jFlag v first (PairModule.linearMap (D₀.inclusion v ≫ (eStart v).hom) (dS v u)) =
          PairModule.linearMap (D₀.inclusion v₀ ≫ (eStart v₀).hom) u) := by
    refine Exists.elim (movingSign_select_positive_long (S := S_pos) («T» := S_neg)
      q₀ hq₀ hY δ hδLowest hm₀ U B hB eStage a hFibre hPositive) fun iSel hImage ↦ ?_
    proof_checkpoint "hSelectedLong"
    let inc (v : SignDeformationRay) : U v iSel ⟶ XFlag v first :=
      ((B v).ι iSel ≫ (eStage v).inv) ≫ (eStart v).hom
    let evInner := ML.parameterEvaluation (splitStage_levi_preservesBracket cL) ξL ZStart
    let iT := bL.ι iSel ≫ eT.inv
    proof_checkpoint "hEvalInc"
    let evOuter (v : SignDeformationRay) :=
      NL.parameterEvaluation (P₀).preservesBracket (χL v) (temperedFactors iSel)
    have hEvalInc (v : SignDeformationRay) (u : (U v iSel).V) :
        evFlag v first (PairModule.linearMap (inc v) u) =
          evInner (PairModule.linearMap iT (evOuter v u)) :=
      planeRay_stage_evaluation NL (P₀).preservesBracket (χL v)
        (W := temperedFactors iSel) (V := TL) (X := XFlag v first)
        iT (eL v) (inc v) (hSummand v iSel).2.2 evInner (evFlag v first) (heL v) u
    proof_checkpoint "hIncNaturality"
    have hIncNaturality (v : SignDeformationRay) (u : (U v₀ iSel).V) :
        jFlag v first (PairModule.linearMap (inc v) (dFibre v iSel u)) =
          PairModule.linearMap (inc v₀) u :=
      planeRay_compact_square (W₀ := U v₀ iSel) (W := U v iSel)
        (X₀ := XFlag v₀ first) (X := XFlag v first)
        (inc v₀) (inc v) (evFlag v₀ first) (evFlag v first) (evOuter v₀) (evOuter v)
        (evInner.comp (PairModule.linearMap iT)) (dFibre v iSel) (jFlag v first)
        (hCancelFlag (U v₀ iSel)) (heFlag v first) (heFibre v iSel)
        (hEvalInc v) (hEvalInc v₀) u
    let D₀ := MovingSignSelectedLong.of_temperedSummand (S := S_pos) («T» := S_neg) U B eStage
      (fun v ↦ (eStage v).inv ≫ a v) iSel δ hImage
    have hA (v : SignDeformationRay) : D₀.long v ≫ (eEnd v).hom =
        inc v ≫ KS.operator v first (path (Fin.last l)) (hLong v) := by
      exact (hSummand v iSel).2.1
    exact ⟨D₀, (fun v ↦ dFibre v iSel), eEnd, (fun v ↦ hdFibre v iSel), hA, hIncNaturality⟩
  proof_checkpoint "hSelectedStage assembled"
  refine Exists.elim hSelectedStage fun D₀ hD ↦ Exists.elim hD fun dS hE ↦ Exists.elim hE fun eDest hData ↦ ?_
  have hA := hData.2.1
  have hIncNaturality := hData.2.2
  let inc (v : SignDeformationRay) := D₀.inclusion v ≫ (eStart v).hom
  let fibreEquiv (v : SignDeformationRay) :=
    LinearEquiv.ofBijective (fibreLinear (D₀.source v₀) (D₀.source v) (dS v)) (hData.1 v)
  let sq (κ : CompactType (compactSymplecticCoordinateAlgebra r)) (v : SignDeformationRay) :
      signMultiplicity κ (D₀.source v) ≃ₗ[ℂ] signMultiplicity κ (D₀.source v₀) :=
    (signMultiplicityEquiv κ (X := D₀.source v₀) (Z := D₀.source v)
      (fibreEquiv v) (fibreNatural (D₀.source v₀) (D₀.source v) (dS v))).symm
  let sp (κ : CompactType (compactSymplecticCoordinateAlgebra r)) (v : SignDeformationRay) (c : Flag) :
      signMultiplicity κ (XFlag v c) ≃ₗ[ℂ] signMultiplicity κ (XFlag v₀ c) :=
    signMultiplicityEquiv κ (X := XFlag v c) (Z := XFlag v₀ c)
      (LinearEquiv.ofBijective (fibreLinear (XFlag v c) (XFlag v₀ c) (jFlag v c)) (hjFlag v c))
      (fibreNatural (XFlag v c) (XFlag v₀ c) (jFlag v c))
  let BMoveRay (v : SignDeformationRay) := KS.operator v first (path 0) (hFirst v)
  have hMoveEqual (v : SignDeformationRay) (p q : Fin r ⊕ Fin r)
      (hin : wₓ (grading first) p < wₓ (grading first) q)
      (hout : wₓ (grading (path 0)) q < wₓ (grading (path 0)) p) :
      wₓ (xRay v) q - wₓ (xRay v) p = wₓ (xRay v₀) q - wₓ (xRay v₀) p := by
    have hEq : wₓ dM.val p = wₓ dM.val q := by
      apply le_antisymm
      · exact le_of_not_gt (fun h ↦ lt_asymm hin (hMovingRefineFirst q p h))
      · exact le_of_not_gt (fun h ↦ lt_asymm hout (hMovingRefineZero p q h))
    have hShift (t : SignDeformationRay) (k : Fin r ⊕ Fin r) :
        wₓ (xRay t) k = wₓ cL k + t.val * wₓ dM.val k := by
      cases k with
      | inl k => change xRay t k = cL k + t.val * dM.val k; rw [hxShift, hdM]
      | inr k => change -xRay t k = -cL k + t.val * (-dM.val k); rw [hxShift, hdM]; ring
    rw [hShift, hShift, hShift, hShift, hEq]
    ring
  have hMoveCompact (v : SignDeformationRay) (z : (XFlag v first).V) :
      PairModule.linearMap (BMoveRay v₀) (jFlag v first z) =
        jFlag v (path 0) (PairModule.linearMap (BMoveRay v) z) :=
    hKSCompact v v₀ first (path 0) (hFirst v) (hFirst v₀)
      (hMoveEqual v) (jFlag v first) (jFlag v (path 0))
      (fun x ↦ congrArg (flagFibre first) (heFlag v first x))
      (fun x ↦ congrArg (flagFibre (path 0)) (heFlag v (path 0) x)) z
  proof_checkpoint "hBFixed"
  have hBFixed (κ : CompactType (compactSymplecticCoordinateAlgebra r)) (v : SignDeformationRay) :
      (sp κ v (path 0)).toLinearMap.comp (mult κ (inc v ≫ BMoveRay v)) =
        (mult κ (inc v₀ ≫ BMoveRay v₀)).comp (sq κ v).toLinearMap := by
    apply LinearMap.ext
    intro t
    apply DFunLike.ext
    intro u
    have hu : dS v (sq κ v t u) = t u := (fibreEquiv v).apply_symm_apply (t u)
    have hinc := (congrArg (fun z ↦ jFlag v first (PairModule.linearMap (inc v) z)) hu.symm).trans
      (hIncNaturality v (sq κ v t u))
    change jFlag v (path 0) (PairModule.linearMap (BMoveRay v) (PairModule.linearMap (inc v) (t u))) =
      PairModule.linearMap (BMoveRay v₀) (PairModule.linearMap (inc v₀) (sq κ v t u))
    exact (hMoveCompact v (PairModule.linearMap (inc v) (t u))).symm.trans
      (congrArg (PairModule.linearMap (BMoveRay v₀)) hinc)
  have hjSign : 0 < j :=
    Exists.elim hmoving fun k hk ↦ (Finset.card_pos.mpr ⟨k, hk.2⟩).trans_eq hS
  have hδExterior : ExteriorTensorDetInverseEmbedding δ := by
    have hColumnPair := signLowestType_complementaryColumns (s := s) (j := j) (k := b)
      δ (by simpa only [hform] using hδ) hlen.symm
    exact Exists.elim hColumnPair fun f hf ↦ ⟨_, _, f, hf.1⟩
  let gallery (κ : CompactType (compactSymplecticCoordinateAlgebra r))
      (hκ : ExteriorTensorDetInverseEmbedding κ) : MovingSignCompactGallery D₀ κ :=
    MovingSignCompactGallery.of_algebraicCocycle (X := XFlag) (τ := κ) D₀ KS l path first hFirst hForward
      hLong inc eDest hA (sq κ) (fun v i ↦ sp κ v (path i)) (hBFixed κ) (hLocal κ hκ)
  let D := D₀.rayIntertwiners (q := q₀) (gallery δ hδExterior)
    (gallery τ (signDetectingType_exteriorTensorEmbedding τ hτ hjSign hlen.symm)) hq₀ hY hδY hm₀
  have hCross (i j : Fin r) :
      wₓ (grading first) (.inl i) ≠ wₓ (grading first) (.inr j) := by
    intro hij
    have hxij := (hSameBlocks first (.inl i) (.inr j)).mpr hij
    exact (centralOrdinaryGrading_signed_eq_iff hs hp η hη hlen hform J x hx
      (.inl i) (.inr j)).mp hxij
  have hDual : MovingSignDualInitial q₀ :=
    centralDual_mixedQuotient_of_frame (grading first) hCross (hBFlag first)
      ZStart (φ v₀ first) (hφOdd v₀ first) q₀ hq₀ (eStart v₀)
  let E' (v : SignDeformationRay) : (D.selectedSource v₀).V ≃ₗ[ℂ] (D.selectedSource v).V :=
    fibreEquiv v
  unfold claim
  refine moving_sign_planes_conclusion_of_selected_fibre hs hp η hη hlen hform J hJ Z S hS Z₀ ν h
    hreal δ τ hδ hτ hmoving q₀ hDual D E'
    (fun v ↦ fibreNatural (D₀.source v₀) (D₀.source v) (dS v)) ?_
  intro C M₁ z parameter I χ X ev E hE he
  proof_checkpoint "hFlagE"
  have hFlagE (v : SignDeformationRay) (z : (X 0).V) :
      jFlag v first (PairModule.linearMap (eStart v).hom (E (v.val : ℂ) z)) =
        PairModule.linearMap (eStart v₀).hom (E 0 z) := by
    let e (w : SignDeformationRay) : fibreHom (X 0) (S_pos w) :=
      @TauCeti.Comodule.Hom.mk ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
        (X 0).V (S_pos w).V _ _ _ _ _ _ (X 0).coaction _ _ (S_pos w).coaction
        (E (w.val : ℂ)).toLinearMap (hE (w.val : ℂ))
    let f (w : SignDeformationRay) :=
      fibreComp (X 0) (S_pos w) (XFlag w first)
        (PairModule.toComoduleHom (PairModule.morphism_intertwines (eStart w).hom)) (e w)
    have hStartEval (w : SignDeformationRay) (y : (X 0).V) :
        evFlag w first (PairModule.linearMap (eStart w).hom (E (w.val : ℂ) y)) =
          ev 0 (atPoint k.ofConv (X 0).coaction y) := by
      calc
        _ = ev (w.val : ℂ) (atPoint k.ofConv (S_pos w).coaction (E (w.val : ℂ) y)) :=
          LinearMap.congr_fun (heStart w) (E (w.val : ℂ) y)
        _ = _ := (congrArg (ev (w.val : ℂ))
          (atPoint_natural k.ofConv (c := (X 0).coaction) (d := (S_pos w).coaction)
            (E (w.val : ℂ)).toLinearMap (hE (w.val : ℂ)) y)).trans
              (he (w.val : ℂ) (atPoint k.ofConv (X 0).coaction y))
    have hf := hCancelFlag (X 0)
      (fibreComp (X 0) (XFlag v first) (XFlag v₀ first) (jFlag v first) (f v)) (f v₀) (fun y ↦
        (heFlag v first (f v y)).trans ((hStartEval v y).trans (hStartEval v₀ y).symm))
    change jFlag v first (f v z) = f v₀ z
    exact DFunLike.congr_fun hf z
  proof_checkpoint "hSelected"
  have hSelected (v : SignDeformationRay) (u : (D.selectedSource v₀).V) :
      E (v.val : ℂ) ((E 0).symm (PairModule.linearMap (D.inclusion v₀) u)) =
        PairModule.linearMap (D.inclusion v) (E' v u) := by
    apply PairModule.injective_of_mono (eStart v).hom
    apply (hjFlag v first).1
    let w := PairModule.linearMap (D.inclusion v₀) u
    have hw := congrArg (PairModule.linearMap (eStart v₀).hom) ((E 0).apply_symm_apply w)
    exact (hFlagE v ((E 0).symm w)).trans (hw.trans (hIncNaturality v u).symm)
  proof_checkpoint "hSelected complete"
  exact hSelected


/-- Proposition 4.5 on the prescribed quotient with discrete planes. -/
theorem moving_sign_planes_prescribed_quotient
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (hJ : (I₀).SameCompactRestrictions J) (Z : PairModule.{0} J.leviPair)
    (S : Finset L) (hS : S.card = j)
    (Z₀ : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (Pℓ) (coords))
      (coords).compact (centralOrdinarySubsetSign s hs S))
    (ν : Module.Dual ℂ (G).splitSpace) (hν : J.IsDominant ν)
    (hreal : ∀ (X : (G).splitSpace) (X₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
      X.val.val = (1 : ℂ) ⊗ₜ[ℝ] X₀ → (ν X).im = 0)
    {Y : PairModule.{0} (P₀).algebraicPair}
    (hY : Y.IsIrreducible)
    (q : J.data.ordinaryFrom Z ν ⟶ Y) (hqs : Function.Surjective (PairModule.linearMap q))
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hδLowest : (originalNativeCompactWeightData r).IsLowest Y.coaction δ)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h)
    (hfixed : ∀ i : L,
      0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val ∧
      (centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val ≤ ℓ ∨
        h ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val))
    (hplanes : ∀ i : Fin (r - s), i.val < s →
      0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i ∧
        centralOrdinaryFactorExponent hs hp η hη hlen hform ν i ≤ ℓ)
    (hmoving : ∃ i ∈ centralSignRayLines hs hp η hη hlen hform ν h, i ∈ S) :
    ∃ (q₀ : centralSignOrdinaryRay hs hp η hη hlen hform J Z ν h 0 ⟶ Y),
      (∃ e : J.data.ordinaryFrom Z ν ≅ centralSignOrdinaryRay hs hp η hη hlen hform J Z ν h 0,
        e.hom ≫ q₀ = q) ∧
      Function.Surjective (PairModule.linearMap q₀) ∧
      MovingSignRayConclusion
        (fun v ↦ centralSignOrdinaryRay hs hp η hη hlen hform J Z ν h v.val)
        (fun v ↦ centralSignOppositeOrdinaryRay hs hp η hη hlen hform J Z ν h v.val)
        Y q₀ δ τ := by
  let X := centralSignOrdinaryRay hs hp η hη hlen hform J Z ν h 0
  exact prescribedQuotient_transport
    (eqToIso (centralSignOrdinaryRay_zero hs hp η hη hlen hform J Z ν h)).symm q hqs
    (fun q₀ : X ⟶ Y ↦ MovingSignRayConclusion
      (fun v ↦ centralSignOrdinaryRay hs hp η hη hlen hform J Z ν h v.val)
      (fun v ↦ centralSignOppositeOrdinaryRay hs hp η hη hlen hform J Z ν h v.val) Y q₀ δ τ)
    (fun q₀ hq₀ ↦ moving_sign_planes_conclusion_for_quotient hs hp η hη hlen hform J hJ Z S hS Z₀ ν hν hreal
      hY δ τ hδLowest hδ hτ ℓ h hℓ hgap hfixed hplanes hmoving q₀ hq₀)

end Planes

end ClassicalFPP.SectionFour
