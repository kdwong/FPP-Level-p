import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.PlaneTransportAction
import AlgebraicFPP.Symplectic.SupportedQuotient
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

/-! Fibre calculations for the moving sign deformation in the presence of discrete planes. -/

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
theorem planeRay_stage_evaluation
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
    (N : OrdinaryInduction.NormalizedData P Q)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    {W V : Representations.{0} Q} {X : Representations.{0} P}
    (f : W ⟶ V) (E : X ≅ (N.parameterFunctor χ hP).obj V)
    (a : (N.parameterFunctor χ hP).obj W ⟶ X)
    (ha : a = (N.parameterFunctor χ hP).map f ≫ E.inv)
    {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (e : V.V →ₗ[ℂ] Z) (p : X.V →ₗ[ℂ] Z)
    (he : (e.comp (N.parameterEvaluation hP χ V)).comp (Representations.linearMap E.hom) = p)
    (u : ((N.parameterFunctor χ hP).obj W).V) :
    p (Representations.linearMap a u) = e (Representations.linearMap f (N.parameterEvaluation hP χ W u)) := by
  subst a
  let z := Representations.linearMap ((N.parameterFunctor χ hP).map f) u
  have hinv : Representations.linearMap E.hom (Representations.linearMap E.inv z) = z :=
    LinearMap.congr_fun (congrArg Representations.linearMap E.inv_hom_id) z
  exact (LinearMap.congr_fun he (Representations.linearMap E.inv z)).symm.trans
    ((congrArg (e.comp (N.parameterEvaluation hP χ V)) hinv).trans
      (congrArg e (LinearMap.congr_fun (N.parameterEvaluation_map hP χ W f) u)))

/-- Compatibility of evaluation determines the compact intertwiner. -/
theorem planeRay_compact_square
    {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {W₀ W X₀ X : Representations.{0} P}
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
      (∀ u, p (Representations.linearMap a u) = e (q u)) →
      (∀ u, p₀ (Representations.linearMap a₀ u) = e (q₀ u)) →
      ∀ u, j (Representations.linearMap a (d u)) = Representations.linearMap a₀ u := by
  letI := W₀.coaction
  letI := W.coaction
  letI := X₀.coaction
  letI := X.coaction
  intro d j cancel hj hd ha ha₀ u
  let i := Representations.toComoduleHom (Representations.morphism_intertwines a)
  let i₀ := Representations.toComoduleHom (Representations.morphism_intertwines a₀)
  have h := cancel (TauCeti.Comodule.Hom.comp j (TauCeti.Comodule.Hom.comp i d)) i₀
    (fun x ↦ (hj (Representations.linearMap a (d x))).trans
      ((ha (d x)).trans ((congrArg e (hd x)).trans (ha₀ x).symm)))
  exact DFunLike.congr_fun h u

abbrev planeRay_frameFibre
    {B C g l : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates C l) [Q.Presentation] (φ : B →ₐc[ℂ] C) (j : l →ₗ⁅ℂ⁆ g)
    (hi : ∀ D : AlgebraicGroupLieAlgebra ℂ C, j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ D))
    (ha : ∀ (k : C →ₐ[ℂ] ℂ) (y : l),
      j (atPoint k Q.adjoint y) = atPoint (k.comp φ.toAlgHom) P.adjoint (j y))
    (hC : AlgebraicPointsSeparate C) (X : Representations.{0} P) :
    X.V ≃ₗ[ℂ] (pairCoordinateTransport P Q φ j hi ha hC X).V :=
  LinearEquiv.refl ℂ X.V

/-- Evaluation of the compact action after a change of Levi coordinates. -/
theorem planeRay_frame_atPoint
    {B C g l : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates C l) [Q.Presentation] (φ : B →ₐc[ℂ] C) (j : l →ₗ⁅ℂ⁆ g)
    (hi : ∀ D : AlgebraicGroupLieAlgebra ℂ C, j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ D))
    (ha : ∀ (k : C →ₐ[ℂ] ℂ) (y : l),
      j (atPoint k Q.adjoint y) = atPoint (k.comp φ.toAlgHom) P.adjoint (j y))
    (hC : AlgebraicPointsSeparate C) (X : Representations.{0} P)
    (k : C →ₐ[ℂ] ℂ) (z : X.V) :
    planeRay_frameFibre P Q φ j hi ha hC X (atPoint (k.comp φ.toAlgHom) X.coaction z) =
      atPoint k (pairCoordinateTransport P Q φ j hi ha hC X).coaction
        (planeRay_frameFibre P Q φ j hi ha hC X z) := by
  rw [pairCoordinateTransport_coaction]
  exact (pairCoordinate_corestrict_atPoint φ X.coaction k z).symm

theorem planeRay_frame_action
    {B C g l : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates C l) [Q.Presentation] (φ : B →ₐc[ℂ] C) (j : l →ₗ⁅ℂ⁆ g)
    (hi : ∀ D : AlgebraicGroupLieAlgebra ℂ C, j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ D))
    (ha : ∀ (k : C →ₐ[ℂ] ℂ) (y : l),
      j (atPoint k Q.adjoint y) = atPoint (k.comp φ.toAlgHom) P.adjoint (j y))
    (hC : AlgebraicPointsSeparate C) (X : Representations.{0} P)
    (Y : l) (z : X.V) :
    planeRay_frameFibre P Q φ j hi ha hC X (X.action (j Y) z) =
      (pairCoordinateTransport P Q φ j hi ha hC X).action Y
        (planeRay_frameFibre P Q φ j hi ha hC X z) := rfl

/-- Pull the evaluation identity through the chosen identification of the
coefficient spaces. The points on the two compact groups correspond under the
contravariant map on coordinate algebras. -/
theorem planeRay_pullback_evaluation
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

theorem planeRay_injective_fibre_zero
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (U : V ≃ₗ[ℂ] W) (z : W) (h : U.symm z = 0) : z = 0 :=
  U.symm.injective (h.trans (map_zero U.symm).symm)

theorem planeRay_compose_point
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

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.leviPair.Presentation :=
  J.leviPresentation

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.cartanPair.Presentation :=
  J.cartanPresentation
local notation "L" => centralOrdinaryLineIndices (n := r) s
local notation "P₀" => originalSymplecticCartanPair r
local notation "I₀" => centralOriginalInductionGeometry s hs hp η hη hlen hform
local notation "Fib" => fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q}
local notation "coords" => centralLinearLeviCoordinates s hs hp η hη hlen hform
local notation "Pℓ" => centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform

attribute [local instance] CategoryTheory.Hom.group

def planeRay_lieEquivOfEq {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {p q : LieSubalgebra ℂ g} (h : p = q) : p ≃ₗ⁅ℂ⁆ q :=
  LieEquiv.ofEq p q (congrArg (fun a : LieSubalgebra ℂ g ↦ (a : Set g)) h)

/-- At a collision of two ordinary lines each absolute block has at most
two axes.  All other blocks are single fibres of the split-axis map. -/
theorem planeRay_twoLine_separating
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

theorem planeRay_inverse_conjugacy {W : Type*} [Group W] {k x y : W}
    (h : k * x = y * k) : k⁻¹ * y = x * k⁻¹ := by
  apply mul_right_cancel (b := k)
  simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using
    congrArg (fun g ↦ k⁻¹ * g) h.symm

/-- Projection of a two-line coroot to any disjoint discrete plane vanishes. -/
theorem planeRay_twoLine_plane (a w : Fin r → ℝ) (p q : Fin r ⊕ Fin r)
    (H₀ : (G).levi)
    (hPr : ∀ i j : Fin r ⊕ Fin r, (centralRealSplitCoordinates s hs H₀.val).val i j =
      if OrdinaryInduction.splitDiagonalWeights (R := ℝ) a i =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) a j then
        (symplecticComplexification (I := Fin r) (zeroSignFlagStageCoroot a w p q).val.val).val i j
      else 0)
    (hPlaneAxis : ∀ (k : OrdinaryInduction.LinearLeviPlaneIndices (Fib)) (l : Fib k.val),
      l.val ≠ Sum.elim id id p ∧ l.val ≠ Sum.elim id id q)
    (k : OrdinaryInduction.LinearLeviPlaneIndices (Fib)) :
    OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (Pℓ) (coords) k H₀ = 0 := by
  rw [centralLinearLevi_plane_matrix s hs hp η hη hlen hform]
  let ix := (coords).planeIndex k
  have hz : (centralRealSplitCoordinates s hs H₀.val).val.submatrix
      (fun i ↦ Sum.inl (ix i).val) (fun i ↦ Sum.inl (ix i).val) = 0 := by
    ext i j
    rw [Matrix.submatrix_apply, hPr]
    split
    · exact zeroSignFlagStageCoroot_entry_eq_zero_of_away a w p q (.inl (ix i).val) (.inl (ix j).val)
        (hPlaneAxis k (ix j)).1 (hPlaneAxis k (ix j)).2
    · rfl
  rw [hz, map_zero]

/-- The sign on the two active axes is trivial on each spectator plane. -/
theorem planeRay_spectator (activeAxes : Finset (Fin r))
    (splitPoint : WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) →ₐ[ℂ] ℂ))
    (b₀ : O →ₐ[ℂ] ℂ)
    (hSplitPointFrame : centralOrdinaryFramePoint hs * splitPoint =
      WithConv.toConv (b₀.comp (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom) *
        centralOrdinaryFramePoint hs)
    (hSplitPointDiagonal : (compactComplexDefiningMatrix r).map splitPoint.ofConv =
      Matrix.diagonal (fun j : Fin r ⊕ Fin r ↦ if Sum.elim id id j ∈ activeAxes then (-1 : ℂ) else 1))
    (k : OrdinaryInduction.LinearLeviPlaneIndices (Fib)) (hAxis : ∀ l : Fib k.val, l.val ∉ activeAxes) :
    RealPlane.planeOrthogonalGenericMatrix.map (b₀.comp ((coords).compact k).toAlgHom) = 1 := by
  have hb := planeRay_sign_frame_fibre_identity hs activeAxes splitPoint b₀
    hSplitPointFrame hSplitPointDiagonal k.val hAxis
  have he : (((coords).matrix k.val).map
      (Algebra.TensorProduct.includeRight : centralOriginalOrdinaryCompactCoordinateAlgebra s hs →ₐ[ℝ] O)).map b₀ = 1 := by
    change ((centralOrdinaryRealFiberCoefficient s hs k.val).map _).map b₀ = 1
    exact (congrArg (fun M ↦ M.map b₀)
      (centralOrdinaryComplexFiberCoefficient_baseChange s hs k.val).symm).trans hb
  exact planeRay_planePoint_identity Fib (coords) k b₀ he

end Planes
end ClassicalFPP.SectionFour
