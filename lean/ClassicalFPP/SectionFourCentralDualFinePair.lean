import AlgebraicFPP.Symplectic.InverseCoordinateCoaction
import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.CoordinateEquivCoaction
import AlgebraicFPP.Symplectic.InnerCoordinates
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralDualCompactTypes
import ClassicalFPP.OrdinaryOppositeTransport
import ClassicalFPP.SectionFourOriginalCompactStabilizer
import ClassicalFPP.SectionFourOriginalContentParabolic
import ClassicalFPP.RightCohomologicalFunctor
import ClassicalFPP.ParabolicCompactHermitian
import ClassicalFPP.LieRestrictionCoinduction
import ClassicalFPP.LieRestrictionTensor
import ClassicalFPP.ZuckermanProduct
import ClassicalFPP.SectionFourOriginalBottomInput
import ClassicalFPP.SectionFourPacketStagesCorrespondence

/-! The actual algebraic pairs of the fine parabolic and its dual. -/

noncomputable section
open Langlands.HarishChandra

set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

/-- A Lie automorphism carrying one radical onto another conjugates
the two adjoint actions, and hence preserves their traces. -/
private theorem radicalTrace_of_transport {g : Type} [LieRing g] [LieAlgebra ℂ g]
    (T : g ≃ₗ⁅ℂ⁆ g) (U W : LieSubalgebra ℂ g) (h : U.map T.toLieHom = W)
    (x : g) (a : Module.End ℂ U) (b : Module.End ℂ W)
    (ha : ∀ u, (a u).val = ⁅x, u.val⁆) (hb : ∀ w, (b w).val = ⁅T x, w.val⁆) :
    LinearMap.trace ℂ U a = LinearMap.trace ℂ W b := by
  let e := (T.ofSubalgebras U W h).toLinearEquiv
  have he : e.conj a = b := by
    apply LinearMap.ext
    intro w
    obtain ⟨u, rfl⟩ := e.surjective w
    change e (a (e.symm (e u))) = b (e u)
    rw [e.symm_apply_apply]
    apply Subtype.ext
    exact (congrArg T (ha u)).trans ((T.map_lie x u.val).trans (hb (e u)).symm)
  exact (LinearMap.trace_conj' a e).symm.trans (congrArg (LinearMap.trace ℂ W) he)

section InnerCoordinate

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]

private theorem atPoint_of_conjugate {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V) {p q t : WithConv (A →ₐ[ℂ] ℂ)}
    (h : t = p * q * p⁻¹) (v : V) :
    atPoint p.ofConv c (atPoint q.ofConv c v) = atPoint t.ofConv c (atPoint p.ofConv c v) := by
  rw [← atPoint_convMul, ← atPoint_convMul, h, mul_assoc (p * q), inv_mul_cancel, mul_one]

/-- Conjugating a transported pair by an algebraic compact point acts on
every module by the action of that point. -/
private def coordinateConjugateIso {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (P : GKCoordinates A l) [P.Presentation] (hA : AlgebraicPointsSeparate A)
    (a b : A ≃ₐc[ℂ] A) (j k : l ≃ₗ⁅ℂ⁆ l)
    (hi : ∀ t, j (P.inclusion t) = P.inclusion (coordinateTangentMap a.toBialgHom t))
    (ha : ∀ (p : A →ₐ[ℂ] ℂ) (x : l),
      j (atPoint p P.adjoint x) = atPoint (p.comp a.toBialgHom.toAlgHom) P.adjoint (j x))
    (hi' : ∀ t, k (P.inclusion t) = P.inclusion (coordinateTangentMap b.toBialgHom t))
    (ha' : ∀ (p : A →ₐ[ℂ] ℂ) (x : l),
      k (atPoint p P.adjoint x) = atPoint (p.comp b.toAlgEquiv.toAlgHom) P.adjoint (k x))
    (p : WithConv (A →ₐ[ℂ] ℂ)) (hk : ∀ x, k x = atPoint p.ofConv P.adjoint (j x))
    (hb : ∀ q : WithConv (A →ₐ[ℂ] ℂ), toConv (q.ofConv.comp b.toAlgEquiv.toAlgHom) =
      p * toConv (q.ofConv.comp a.toAlgEquiv.toAlgHom) * p⁻¹)
    (Y : Representations.{0} P) :
    (pairCoordinateTransportFunctor P P a.toBialgHom j.toLieHom hi ha hA).obj Y ≅
      (pairCoordinateEquivalenceOfIso P P hA b k hi' ha').functor.obj Y := by
  let f := atPoint p.ofConv Y.coaction
  refine Representations.isoOfBijective (Representations.ofMap f ⟨?_, ?_⟩)
    ((pointRepresentation Y.coaction).apply_bijective p)
  · intro x v
    change f (Y.action (j x) v) = Y.action (k x) (f v)
    rw [hk]
    exact Y.atPoint_action p.ofConv (j x) v
  · change ((pairCoordinateEquivalenceOfIso P P hA b k hi' ha').functor.obj Y).coact.comp f =
      (TensorProduct.map f LinearMap.id).comp
        (pairCoordinateTransport P P a.toBialgHom j.toLieHom hi ha hA Y).coact
    unfold Representations.coact
    rw [pairCoordinateTransport_coaction, pairCoordinateEquivalenceOfIso_coaction]
    refine (colinear_of_algebraicPoints hA
      (c := corestrictRationalComodule a.toBialgHom.toCoalgHom Y.coaction)
      (d := corestrictRationalComodule b.toBialgHom.toCoalgHom Y.coaction) f ?_).symm
    intro q v
    rw [pairCoordinate_corestrict_atPoint a.toBialgHom,
      pairCoordinate_corestrict_atPoint b.toBialgHom]
    exact atPoint_of_conjugate Y.coaction (hb (toConv q)) v

end InnerCoordinate

variable (r : ℕ)
local notation "A₀" => compactSymplecticCoordinateAlgebra r
local notation "A" => (ℂ ⊗[ℝ] A₀)
local notation "P₀" => originalSymplecticCartanPair r
local notation "P" => (P₀).pairCoordinates
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "R" => centralReverseCompactPoint r
local notation "Φ" => centralDualCompactCoordinate r
local notation "T" => centralDualOrderedLie r
local notation "hA" => compactCoordinateAlgebraicPointsSeparate r
local notation "Pts" => WithConv (A →ₐ[ℂ] ℂ)

private local instance : IsKilling ℝ g₀ := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

/-- The compact map matching the ordered dual Lie equivalence. -/
def centralDualOrderedCoordinate : A ≃ₐc[ℂ] A := (innerCoordinateEquiv hA R).trans Φ

local notation "Ψ" => centralDualOrderedCoordinate r

private theorem centralDualOrdered_point (q : Pts) :
    toConv (q.ofConv.comp (Ψ).toAlgEquiv.toAlgHom) =
      R * toConv (q.ofConv.comp (Φ).toAlgEquiv.toAlgHom) * R⁻¹ := by
  change toConv ((q.ofConv.comp (Φ).toAlgEquiv.toAlgHom).comp
    (innerCoordinateEquiv hA R).toAlgEquiv.toAlgHom) = _
  exact innerCoordinateEquiv_point hA R _

theorem centralDualOrderedPair_inclusion (D : AlgebraicGroupLieAlgebra ℂ A) :
    T ((P).inclusion D) = (P).inclusion (coordinateTangentMap (Ψ).toBialgHom D) := by
  simp only [centralDualOrderedLie, LieEquiv.trans_apply, atPointLieEquiv_apply]
  change atPoint (R).ofConv (P).adjoint (centralDualLie r ((P).inclusion D)) = _
  rw [centralDualPair_inclusion]
  have h := (P).inclusion_conjugateTangent (P₀).preservesBracket (P₀).adjoint_differential
    (LieAlgebra.center_eq_bot («R» := ℂ) (L := g)) R
    (coordinateTangentMap (Φ).toBialgHom D)
  have ht := innerCoordinateEquiv_tangent hA R
    (coordinateTangentMap (Φ).toBialgHom D)
  have hc := DFunLike.congr_fun (coordinateTangentMap_comp
    (innerCoordinateEquiv hA R).toBialgHom (Φ).toBialgHom) D
  exact h.trans ((congrArg (P).inclusion ht).symm.trans
    (congrArg (P).inclusion hc).symm)

theorem centralDualOrderedPair_adjoint (q : A →ₐ[ℂ] ℂ) (z : g) :
    T (atPoint q (P).adjoint z) = atPoint (q.comp (Ψ).toAlgEquiv.toAlgHom) (P).adjoint (T z) := by
  simp only [centralDualOrderedLie, LieEquiv.trans_apply, atPointLieEquiv_apply]
  change atPoint (R).ofConv (P).adjoint (centralDualLie r (atPoint q (P).adjoint z)) =
    atPoint (q.comp (Ψ).toAlgEquiv.toAlgHom) (P).adjoint
      (atPoint (R).ofConv (P).adjoint (centralDualLie r z))
  rw [centralDualPair_adjoint]
  exact atPoint_of_conjugate (P).adjoint (centralDualOrdered_point r (toConv q)) (centralDualLie r z)

def centralDualOrderedEquivalence : Representations.{0} P ≌ Representations.{0} P :=
  pairCoordinateEquivalenceOfIso P P hA Ψ T
    (centralDualOrderedPair_inclusion r) (centralDualOrderedPair_adjoint r)

/-- Ordering the dual coordinates by the reversing compact point
does not change the isomorphism class of the dual module. -/
def centralDualOrderedModuleIso (Y : Representations.{0} P) :
    (centralDualFunctor r).obj Y ≅ (centralDualOrderedEquivalence r).functor.obj Y :=
  coordinateConjugateIso P hA Φ Ψ (centralDualLie r) T
    (centralDualPair_inclusion r) (centralDualPair_adjoint r)
    (centralDualOrderedPair_inclusion r) (centralDualOrderedPair_adjoint r) R
    (fun x ↦ by simp only [centralDualOrderedLie, LieEquiv.trans_apply, atPointLieEquiv_apply])
    (centralDualOrdered_point r) Y

private theorem compactLevi_bialgebra_factor (c : Fin r → ℝ)
    {E : Type} [CommRing E] [Bialgebra ℂ E] (p : A →ₐc[ℂ] E)
    (hp : TensorProduct.map LinearMap.id p.toLinearMap
      ((P).adjoint.coact (originalNativeParameterElement r c)) =
      originalNativeParameterElement r c ⊗ₜ[ℂ] (1 : E)) :
    ∃ f : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c) →ₐc[ℂ] E,
      f.comp (compactLeviComplexRestriction r c) = p := by
  let B := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c
  let q := compactLeviComplexRestriction r c
  obtain ⟨b, hb⟩ := exists_compactLeviComplex_factor r c p.toAlgHom
    ((originalAdjoint_specialize_grading_fixed_iff r c p.toAlgHom).mp hp)
  have he (x : A) : b (q x) = p x := AlgHom.congr_fun hb x
  let f := BialgHom.ofAlgHom b (by
    apply AlgHom.ext
    intro y
    obtain ⟨x, rfl⟩ := compactLeviComplexRestriction_surjective r c y
    change Bialgebra.counitAlgHom ℂ E (b (q x)) = Bialgebra.counitAlgHom ℂ B (q x)
    rw [he]
    exact (AlgHom.congr_fun (BialgHom.counitAlgHom_comp p) x).trans
      (AlgHom.congr_fun (BialgHom.counitAlgHom_comp q) x).symm) (by
    apply AlgHom.ext
    intro y
    obtain ⟨x, rfl⟩ := compactLeviComplexRestriction_surjective r c y
    change Algebra.TensorProduct.map b b (Bialgebra.comulAlgHom ℂ B (q x)) =
      Bialgebra.comulAlgHom ℂ E (b (q x))
    have hq := (AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom q) x).symm
    dsimp only [AlgHom.comp_apply] at hq
    rw [he]
    calc
      _ = Algebra.TensorProduct.map b b
          (Algebra.TensorProduct.map q.toAlgHom q.toAlgHom (Bialgebra.comulAlgHom ℂ A x)) :=
        congrArg (Algebra.TensorProduct.map b b) hq
      _ = _ := by
        change ((Algebra.TensorProduct.map b b).comp
          (Algebra.TensorProduct.map q.toAlgHom q.toAlgHom)) (Bialgebra.comulAlgHom ℂ A x) = _
        rw [← Algebra.TensorProduct.map_comp, hb]
        exact AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom p) x)
  exact ⟨f, DFunLike.ext _ _ he⟩

private theorem compactLevi_transport_factor (c c' : Fin r → ℝ)
    (a : A →ₐc[ℂ] A) (j : g ≃ₗ⁅ℂ⁆ g)
    (hadj : ∀ (p : A →ₐ[ℂ] ℂ) x,
      j (atPoint p (P).adjoint x) = atPoint (p.comp a.toAlgHom) (P).adjoint (j x))
    (hgrade : j (originalNativeParameterElement r c') = originalNativeParameterElement r c) :
    ∃ b : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c) →ₐc[ℂ]
          (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c'),
      (b).comp (compactLeviComplexRestriction r c) =
        (compactLeviComplexRestriction r c').comp a := by
  let x := originalNativeParameterElement r c'
  let q := compactLeviComplexRestriction r c'
  have he : TensorProduct.map j.toLinearMap LinearMap.id ((P).adjoint.coact x) =
      TensorProduct.map LinearMap.id a.toLinearMap ((P).adjoint.coact (j x)) := by
    apply tensor_eq_of_algebraicPoints hA
    intro p
    rw [LinearMap.tensorComponent_map, LinearMap.tensorComponent_map,
      LinearMap.comp_id, LinearMap.id_apply]
    exact hadj p x
  apply compactLevi_bialgebra_factor r c (q.comp a)
  have h₁ : TensorProduct.map LinearMap.id q.toLinearMap ((P).adjoint.coact x) =
      x ⊗ₜ[ℂ] (1 : ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c') :=
    originalCompactLeviAdjoint_fixes_grading r c'
  have h₂ := congrArg (TensorProduct.map LinearMap.id q.toLinearMap) he
  rw [TensorProduct.map_map, TensorProduct.map_map, LinearMap.id_comp, LinearMap.id_comp] at h₂
  rw [← hgrade]
  change TensorProduct.map LinearMap.id (q.toLinearMap.comp a.toLinearMap)
    ((P).adjoint.coact (j x)) = _
  rw [← h₂, LinearMap.comp_id, show TensorProduct.map j.toLinearMap q.toLinearMap ((P).adjoint.coact x) =
      TensorProduct.map j.toLinearMap LinearMap.id
        (TensorProduct.map LinearMap.id q.toLinearMap ((P).adjoint.coact x)) by
      rw [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp],
    h₁, TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

private theorem compactLevi_transport (c c' : Fin r → ℝ)
    (a : A ≃ₐc[ℂ] A) (j : g ≃ₗ⁅ℂ⁆ g)
    (hadj : ∀ (p : A →ₐ[ℂ] ℂ) x,
      j (atPoint p (P).adjoint x) = atPoint (p.comp a.toAlgEquiv.toAlgHom) (P).adjoint (j x))
    (hgrade : j (originalNativeParameterElement r c') = originalNativeParameterElement r c) :
    ∃ b : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c) ≃ₐc[ℂ]
          (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c'),
      (b).toBialgHom.comp (compactLeviComplexRestriction r c) =
        (compactLeviComplexRestriction r c').comp a.toBialgHom := by
  obtain ⟨b, hb⟩ := compactLevi_transport_factor r c c' a.toBialgHom j hadj hgrade
  have hadj' (p : A →ₐ[ℂ] ℂ) (x : g) :
      j.symm (atPoint p (P).adjoint x) =
        atPoint (p.comp a.symm.toAlgEquiv.toAlgHom) (P).adjoint (j.symm x) := by
    apply j.injective
    change j (j.symm (atPoint p (P).adjoint x)) =
      j (atPoint (p.comp a.symm.toAlgEquiv.toAlgHom) (P).adjoint (j.symm x))
    rw [LieEquiv.apply_symm_apply, hadj, LieEquiv.apply_symm_apply]
    have he : (p.comp a.symm.toAlgEquiv.toAlgHom).comp a.toAlgEquiv.toAlgHom = p :=
      AlgHom.ext fun y ↦ congrArg p (a.symm_apply_apply y)
    rw [he]
  obtain ⟨b', hb'⟩ := compactLevi_transport_factor r c' c a.symm.toBialgHom j.symm hadj'
    (j.symm_apply_eq.mpr hgrade.symm)
  have hb₁ (x : A) : b (compactLeviComplexRestriction r c x) =
      compactLeviComplexRestriction r c' (a x) := DFunLike.congr_fun hb x
  have hb₂ (x : A) : b' (compactLeviComplexRestriction r c' x) =
      compactLeviComplexRestriction r c (a.symm x) := DFunLike.congr_fun hb' x
  have h₁ : b'.comp b = BialgHom.id ℂ _ := by
    ext y
    obtain ⟨x, rfl⟩ := compactLeviComplexRestriction_surjective r c y
    change b' (b (compactLeviComplexRestriction r c x)) = compactLeviComplexRestriction r c x
    rw [hb₁, hb₂, a.symm_apply_apply]
  have h₂ : (b).comp b' = BialgHom.id ℂ _ := by
    ext y
    obtain ⟨x, rfl⟩ := compactLeviComplexRestriction_surjective r c' y
    change b (b' (compactLeviComplexRestriction r c' x)) = compactLeviComplexRestriction r c' x
    rw [hb₂, hb₁, a.apply_symm_apply]
  exact ⟨BialgEquiv.ofBialgHom b b' h₂ h₁, hb⟩

section Fine

variable (μ : Fin r → ℤ)
local notation "c" => signedContent μ
local notation "cᵈ" => signedContent (dualWeight μ)
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c
local notation "Bᵈ" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r cᵈ
local notation "b" => compactLeviComplexRestriction r c
local notation "bᵈ" => compactLeviComplexRestriction r cᵈ

private theorem dualWeight_involutive_fine : dualWeight (dualWeight μ) = μ := by
  funext i
  simp only [dualWeight, Fin.rev_rev, neg_neg]

private theorem centralDualFineCoordinate_exists :
    ∃ a : B ≃ₐc[ℂ] Bᵈ, a.toBialgHom.comp b = (bᵈ).comp (Ψ).toBialgHom :=
  compactLevi_transport r c cᵈ Ψ T (centralDualOrderedPair_adjoint r) (by
    simpa only [dualWeight_involutive_fine, originalContentGrading] using
      centralDualOrderedLie_contentGrading r (dualWeight μ))

/-- The compact restriction square on the actual fine stabilizers. -/
def centralDualFineCoordinate : B ≃ₐc[ℂ] Bᵈ :=
  (centralDualFineCoordinate_exists r μ).choose

theorem centralDualFineCoordinate_restriction :
    (centralDualFineCoordinate r μ).toBialgHom.comp b = (bᵈ).comp (Ψ).toBialgHom :=
  (centralDualFineCoordinate_exists r μ).choose_spec

local notation "E" => centralDualFineCoordinate r μ
local notation "P₁" => originalCompactLeviAmbientPair r c
local notation "P₂" => originalCompactLeviAmbientPair r cᵈ
local notation "hB₂" => compactLeviComplexAlgebraicPointsSeparate r cᵈ

theorem centralDualFineAmbient_inclusion (X : AlgebraicGroupLieAlgebra ℂ Bᵈ) :
    T ((P₂).inclusion X) = (P₁).inclusion (coordinateTangentMap (E).toBialgHom X) :=
  compactSquare_transport_inclusion P P (Ψ).toBialgHom (T).toLieHom
    (centralDualOrderedPair_inclusion r)
    (originalCompactLeviRestriction r c) (originalCompactLeviRestriction r cᵈ)
    (E).toBialgHom (centralDualFineCoordinate_restriction r μ) X

theorem centralDualFineAmbient_adjoint (p : Bᵈ →ₐ[ℂ] ℂ) (x : g) :
    T (atPoint p (P₂).adjoint x) =
      atPoint (p.comp (E).toAlgEquiv.toAlgHom) (P₁).adjoint (T x) :=
  compactSquare_transport_adjoint P P (Ψ).toBialgHom (T).toLieHom
    (centralDualOrderedPair_adjoint r)
    (originalCompactLeviRestriction r c) (originalCompactLeviRestriction r cᵈ)
    (E).toBialgHom (centralDualFineCoordinate_restriction r μ) p x

def centralDualFineAmbientEquivalence : Representations.{0} P₁ ≌ Representations.{0} P₂ :=
  pairCoordinateEquivalenceOfIso P₁ P₂ hB₂ E T
    (centralDualFineAmbient_inclusion r μ) (centralDualFineAmbient_adjoint r μ)

private theorem centralDualFineSubalgebras :
    (originalGradedParabolic r cᵈ).map (T).toLieHom = originalGradedParabolic r c ∧
    (originalGradedLevi r cᵈ).map (T).toLieHom = originalGradedLevi r c ∧
    (originalGradedRadical r cᵈ).map (T).toLieHom = originalGradedRadical r c := by
  simpa only [dualWeight_involutive_fine] using
    centralDualOrderedLie_content_subalgebras r (dualWeight μ)

def centralDualFineParabolicLie :
    originalGradedParabolic r cᵈ ≃ₗ⁅ℂ⁆ originalGradedParabolic r c :=
  (T).ofSubalgebras _ _ (centralDualFineSubalgebras r μ).1

def centralDualFineLeviLie :
    originalGradedLevi r cᵈ ≃ₗ⁅ℂ⁆ originalGradedLevi r c :=
  (T).ofSubalgebras _ _ (centralDualFineSubalgebras r μ).2.1

def centralDualFineRadicalLie :
    originalGradedRadical r cᵈ ≃ₗ⁅ℂ⁆ originalGradedRadical r c :=
  (T).ofSubalgebras _ _ (centralDualFineSubalgebras r μ).2.2

private theorem centralDualFineSubalgebra_inclusion
    {L M : LieSubalgebra ℂ g} {U : GKCoordinates B L} {W : GKCoordinates Bᵈ M}
    (j : M ≃ₗ⁅ℂ⁆ L)
    (hj : ∀ x, (j x : g) = T (x : g))
    (hU : (L).incl.comp (U).inclusion = (P₁).inclusion)
    (hW : M.incl.comp W.inclusion = (P₂).inclusion)
    (D : AlgebraicGroupLieAlgebra ℂ Bᵈ) :
    j (W.inclusion D) = (U).inclusion (coordinateTangentMap (E).toBialgHom D) := by
  apply Subtype.ext
  rw [hj]
  exact (congrArg T (DFunLike.congr_fun hW D)).trans
    ((centralDualFineAmbient_inclusion r μ D).trans
      (DFunLike.congr_fun hU (coordinateTangentMap (E).toBialgHom D)).symm)

private theorem centralDualFineSubalgebra_adjoint
    {L M : LieSubalgebra ℂ g} {U : GKCoordinates B L} {W : GKCoordinates Bᵈ M}
    (j : M ≃ₗ⁅ℂ⁆ L)
    (hj : ∀ x, (j x : g) = T (x : g))
    (hU : ((L).incl.toLinearMap.rTensor B).comp (U).adjoint.coact =
      (P₁).adjoint.coact.comp (L).incl.toLinearMap)
    (hW : (M.incl.toLinearMap.rTensor Bᵈ).comp W.adjoint.coact =
      (P₂).adjoint.coact.comp M.incl.toLinearMap)
    (p : Bᵈ →ₐ[ℂ] ℂ) (x : M) :
    j (atPoint p W.adjoint x) = atPoint (p.comp (E).toAlgEquiv.toAlgHom) (U).adjoint (j x) := by
  have hp (q : B →ₐ[ℂ] ℂ) (y : L) :
      ((atPoint q (U).adjoint y : L) : g) = atPoint q (P₁).adjoint (y : g) :=
    (atPoint_natural q L.incl.toLinearMap hU y).symm
  have hq :
      ((atPoint p W.adjoint x : M) : g) = atPoint p (P₂).adjoint (x : g) :=
    (atPoint_natural p M.incl.toLinearMap hW x).symm
  apply Subtype.ext
  rw [hj, hp, hq, hj]
  exact centralDualFineAmbient_adjoint r μ p (x : g)

def centralDualFineLeviEquivalence :
    Representations.{0} (originalGradedLeviPair r c) ≌ Representations.{0} (originalGradedLeviPair r cᵈ) :=
  pairCoordinateEquivalenceOfIso _ _ hB₂ E (centralDualFineLeviLie r μ)
    (centralDualFineSubalgebra_inclusion r μ _ (fun _ ↦ rfl)
      (originalGradedLeviPair_inclusion r c) (originalGradedLeviPair_inclusion r cᵈ))
    (centralDualFineSubalgebra_adjoint r μ _ (fun _ ↦ rfl)
      (originalGradedLeviPair_adjoint r c) (originalGradedLeviPair_adjoint r cᵈ))

def centralDualFineParabolicEquivalence :
    Representations.{0} (originalGradedParabolicPair r c) ≌
      Representations.{0} (originalGradedParabolicPair r cᵈ) :=
  pairCoordinateEquivalenceOfIso _ _ hB₂ E (centralDualFineParabolicLie r μ)
    (centralDualFineSubalgebra_inclusion r μ _ (fun _ ↦ rfl)
      (originalGradedParabolicPair_inclusion r c) (originalGradedParabolicPair_inclusion r cᵈ))
    (centralDualFineSubalgebra_adjoint r μ _ (fun _ ↦ rfl)
      (originalGradedParabolicPair_adjoint r c) (originalGradedParabolicPair_adjoint r cᵈ))

theorem centralDualFine_projection (X : originalGradedParabolic r cᵈ) :
    centralDualFineLeviLie r μ (originalGradedLeviProjection r cᵈ X) =
      originalGradedLeviProjection r c (centralDualFineParabolicLie r μ X) := by
  have hsplit := originalGradedParabolic_exists_split r cᵈ X
  obtain ⟨Y, U, hX⟩ := hsplit
  change centralDualFineLeviLie r μ (originalGradedLeviLinear r cᵈ (X : g)) =
    originalGradedLeviLinear r c (T (X : g))
  rw [originalGradedLeviLinear_split r cᵈ _ Y U hX]
  exact (originalGradedLeviLinear_split r c _ (centralDualFineLeviLie r μ Y)
    (centralDualFineRadicalLie r μ U) (by rw [hX, map_add]; rfl)).symm

variable (hμ : Antitone μ) (hc : signedContent μ ≠ (0 : Fin r → ℝ))
  (hcDual : signedContent (dualWeight μ) ≠ (0 : Fin r → ℝ))

local notation "Q₁" => originalContentParabolic r μ hμ hc
local notation "Q₂" => originalContentParabolic r (dualWeight μ) (dualWeight_antitone μ hμ) hcDual

include hμ hc hcDual in
theorem centralDualFine_radicalTrace (X : (Q₂).q) :
    LinearMap.trace ℂ (Q₂).u ((Q₂).radicalAction X) =
      LinearMap.trace ℂ (Q₁).u ((Q₁).radicalAction (centralDualFineParabolicLie r μ X)) := by
  exact radicalTrace_of_transport T (Q₂).u (Q₁).u (centralDualFineSubalgebras r μ).2.2
    X.val ((Q₂).radicalAction X) ((Q₁).radicalAction (centralDualFineParabolicLie r μ X))
    ((Q₂).radical_lie X) ((Q₁).radical_lie (centralDualFineParabolicLie r μ X))

/-- Naturality of derived compact induction for the actual fine compact
restriction square, in every degree. -/
def centralDualFineDerivedIso (k : ℕ) :
    Representations.zuckermanDerived (P₀).preservesBracket (Q₁).ambient_preservesBracket
        (b).toCoalgHom.toLinearMap k ⋙ (centralDualOrderedEquivalence r).functor ≅
      (centralDualFineAmbientEquivalence r μ).functor ⋙
        Representations.zuckermanDerived (P₀).preservesBracket (Q₂).ambient_preservesBracket
          (bᵈ).toCoalgHom.toLinearMap k :=
  Representations.zuckermanDerivedIsoOfPairEquivalences
    (originalCompactLeviRestriction r c) (originalCompactLeviRestriction r cᵈ)
    (centralDualOrderedEquivalence r) (centralDualFineAmbientEquivalence r μ)
    (pairTransportCompactSquare P P (Ψ).toBialgHom (T).toLieHom
      (centralDualOrderedPair_inclusion r) (centralDualOrderedPair_adjoint r) hA
      (originalCompactLeviRestriction r c) (originalCompactLeviRestriction r cᵈ)
      (E).toBialgHom (centralDualFineCoordinate_restriction r μ) hB₂
      (centralDualFineAmbient_inclusion r μ) (centralDualFineAmbient_adjoint r μ))
    (P₀).preservesBracket (Q₁).ambient_preservesBracket (P₀).preservesBracket
    (Q₂).ambient_preservesBracket k

set_option maxHeartbeats 850000 in
include hμ hc hcDual in
theorem centralDualFine_determinant :
    E (Q₁).determinantCharacter = (Q₂).determinantCharacter := by
  apply hB₂
  intro p
  let q := p.comp (E).toAlgEquiv.toAlgHom
  let e : (Q₂).u ≃ₗ[ℂ] (Q₁).u := (centralDualFineRadicalLie r μ).toLinearEquiv
  have hpoint (x : (Q₂).u) :
      e (atPoint p (Q₂).radicalCoaction x) = atPoint q (Q₁).radicalCoaction (e x) := by
    have h₁ : ((atPoint p (Q₂).radicalCoaction x : (Q₂).u) : g) =
        atPoint p (Q₂).ambientPair.adjoint (x : g) :=
      (atPoint_natural p (Q₂).u.incl.toLinearMap (Q₂).radical_adjoint x).symm
    have h₂ : ((atPoint q (Q₁).radicalCoaction (e x) : (Q₁).u) : g) =
        atPoint q (Q₁).ambientPair.adjoint (e x : g) :=
      (atPoint_natural q (Q₁).u.incl.toLinearMap (Q₁).radical_adjoint (e x)).symm
    apply Subtype.ext
    change T ((atPoint p (Q₂).radicalCoaction x : (Q₂).u) : g) =
      (atPoint q (Q₁).radicalCoaction (e x) : (Q₁).u).val
    rw [h₁, h₂]
    exact centralDualFineAmbient_adjoint r μ p (x : g)
  have he : e.conj (atPoint p (Q₂).radicalCoaction) = atPoint q (Q₁).radicalCoaction := by
    apply LinearMap.ext
    intro x
    change e (atPoint p (Q₂).radicalCoaction (e.symm x)) = _
    rw [hpoint, e.apply_symm_apply]
  change q (Q₁).determinantCharacter = p (Q₂).determinantCharacter
  exact (det_atPoint q (Q₁).radicalCoaction).symm.trans
    ((congrArg LinearMap.det he.symm).trans
      ((LinearMap.det_conj (atPoint p (Q₂).radicalCoaction) e).trans
        (det_atPoint p (Q₂).radicalCoaction)))

private theorem centralDualFine_compact_map :
    (P₀).k.map (T).toLieHom = (P₀).k := by
  have hle : (P₀).k.map (T).toLieHom ≤ (P₀).k := by
    have hk : (P).inclusion.range = (P₀).k := (P₀).range_eq_fixed
    rw [← hk]
    rintro _ ⟨_, ⟨D, rfl⟩, rfl⟩
    exact ⟨coordinateTangentMap (Ψ).toBialgHom D, (centralDualOrderedPair_inclusion r D).symm⟩
  apply LieSubalgebra.toSubmodule_injective
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((T).toLinearEquiv.finrank_map_eq (P₀).k.toSubmodule)
  exact hle

theorem centralDualFine_degree : (Q₂).degree = (Q₁).degree := by
  have hm : ((Q₂).u ⊓ (P₀).k).map (T).toLieHom = (Q₁).u ⊓ (P₀).k := by
    have hu : (Q₂).u.map (T).toLieHom = (Q₁).u := (centralDualFineSubalgebras r μ).2.2
    refine Eq.trans ?_ (congrArg₂ (fun U V : LieSubalgebra ℂ g ↦ U ⊓ V) hu (centralDualFine_compact_map r))
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.map_inf (T).toLinearEquiv.toLinearMap
      (p := (Q₂).u.toSubmodule) (q := (P₀).k.toSubmodule) (T).injective
  exact ((T).ofSubalgebras _ _ hm).toLinearEquiv.finrank_eq

local notation "F" => (centralDualOrderedEquivalence r).functor
local notation "G" => centralDualFineAmbientEquivalence r μ
local notation "U" => centralDualFineParabolicEquivalence r μ
local notation "L" => centralDualFineLeviEquivalence r μ

-- Transporting coefficients commutes with twisting by a character.
private theorem dualFine_shift_map {D D' V : Type}
    [CommRing D] [Bialgebra ℂ D] [CommRing D'] [Bialgebra ℂ D']
    [AddCommGroup V] [Module ℂ V] (φ : D ≃ₐc[ℂ] D')
    {a : D} {a' : D'} (ha : φ a = a') (δ : V →ₗ[ℂ] V ⊗[ℂ] D) :
    let m := φ.toBialgHom.toCoalgHom.toLinearMap.lTensor V
    ((shift V a').comp (m.comp δ)).comp LinearMap.id =
      (TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) (LinearMap.id : D' →ₗ[ℂ] D')).comp
        (m.comp ((shift V a).comp δ)) := by
  intro m
  rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply]
  induction δ v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t u ht hu => simp only [map_add, ht, hu]
  | tmul w x =>
    simp only [m, shift, LinearMap.lTensor_tmul]
    change w ⊗ₜ[ℂ] (φ x * a') = w ⊗ₜ[ℂ] φ (x * a)
    rw [map_mul, ha]

private theorem dualFine_normalized_action {D D' 𝔰 : Type}
    [CommRing D] [HopfAlgebra ℝ D] [CommRing D'] [HopfAlgebra ℂ D']
    [LieRing 𝔰] [LieAlgebra ℝ 𝔰] [FiniteDimensional ℝ 𝔰] [IsSemisimple ℝ 𝔰]
    [IsKilling ℂ (ℂ ⊗[ℝ] 𝔰)] {J : CartanPair D 𝔰} [J.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic J D') [Q.ambientPair.Presentation]
    (Z : Representations.{0} Q.leviPair) (x : Q.q) (v : Z.V) :
    (Q.normalizedParabolic Z).action x v =
      Z.action (Q.projection x) v + LinearMap.trace ℂ Q.u (Q.radicalAction x) • v := by
  change Q.leviDeterminantTwist Z.action (Q.projection x) v = _
  rw [Q.leviDeterminantTwist_apply, Q.trace_radicalAction_eq_trace_levi x]

section CoordinateSquare

variable {D D' 𝔤 𝔥 : Type} [CommRing D] [HopfAlgebra ℂ D]
  [CommRing D'] [HopfAlgebra ℂ D'] [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  [LieRing 𝔥] [LieAlgebra ℂ 𝔥]

private abbrev dualFine_compatible (M : GKCoordinates D 𝔤) [M.Presentation] (N : GKCoordinates D' 𝔥) [N.Presentation]
    (φ : D ≃ₐc[ℂ] D') (j : 𝔥 ≃ₗ⁅ℂ⁆ 𝔤) : Prop :=
  (∀ x, j (N.inclusion x) = M.inclusion (coordinateTangentMap φ.toBialgHom x)) ∧
  ∀ (p : D' →ₐ[ℂ] ℂ) x, j (atPoint p N.adjoint x) =
    atPoint (p.comp φ.toAlgEquiv.toAlgHom) M.adjoint (j x)

private abbrev dualFine_transport {M : GKCoordinates D 𝔤} [M.Presentation] {N : GKCoordinates D' 𝔥} [N.Presentation]
    {φ : D ≃ₐc[ℂ] D'} {j : 𝔥 ≃ₗ⁅ℂ⁆ 𝔤} (hs : AlgebraicPointsSeparate D')
    (hj : dualFine_compatible M N φ j) : Representations.{0} M ⥤ Representations.{0} N :=
  (pairCoordinateEquivalenceOfIso M N hs φ j hj.1 hj.2).functor

end CoordinateSquare

section ParabolicSquare

variable {D D' D₀ 𝔰 : Type} [CommRing D₀] [HopfAlgebra ℝ D₀]
  [CommRing D] [HopfAlgebra ℂ D] [CommRing D'] [HopfAlgebra ℂ D']
  [LieRing 𝔰] [LieAlgebra ℝ 𝔰] [FiniteDimensional ℝ 𝔰] [IsSemisimple ℝ 𝔰]
  [IsKilling ℂ (ℂ ⊗[ℝ] 𝔰)] {J : CartanPair D₀ 𝔰} [J.pairCoordinates.Presentation]
  (H : ProperThetaStableParabolic J D) [H.ambientPair.Presentation] (H' : ProperThetaStableParabolic J D') [H'.ambientPair.Presentation]
  (hs : AlgebraicPointsSeparate D') (φ : D ≃ₐc[ℂ] D') (j : H'.q ≃ₗ⁅ℂ⁆ H.q)
  (hj : dualFine_compatible H.parabolicPair H'.parabolicPair φ j)

private def dualFine_normalizedParabolicIso (k : H'.l ≃ₗ⁅ℂ⁆ H.l)
    (hk : dualFine_compatible H.leviPair H'.leviPair φ k)
    (hdet : φ H.determinantCharacter = H'.determinantCharacter) (Z : Representations.{0} H.leviPair)
    (hproj : ∀ x : H'.q, k (H'.projection x) = H.projection (j x))
    (htrace : ∀ x : H'.q, LinearMap.trace ℂ H'.u (H'.radicalAction x) =
      LinearMap.trace ℂ H.u (H.radicalAction (j x))) :
    (dualFine_transport hs hj).obj (H.normalizedParabolic Z) ≅
      H'.normalizedParabolic ((dualFine_transport hs hk).obj Z) :=
  by
    refine Representations.isoOfLinearEquiv (LinearEquiv.refl ℂ Z.V) ⟨?_,?_⟩
    · intro x v
      refine (dualFine_normalized_action H Z (j x) v).trans
        (Eq.trans ?_ (dualFine_normalized_action H' ((dualFine_transport hs hk).obj Z) x v).symm)
      exact congrArg₂ (fun (u w : Z.V) ↦ u + w)
        (congrArg (fun z : H.l ↦ Z.action z v) (hproj x).symm)
        (congrArg (fun t : ℂ ↦ t • v) (htrace x).symm)
    · simp only [dualFine_transport, pairCoordinateEquivalenceOfIso_coact,
        ProperThetaStableParabolic.normalizedParabolic_coact]
      exact dualFine_shift_map (V := Z.V) φ hdet Z.coact

private def dualFine_lieRestrictionSquare (t : (ℂ ⊗[ℝ] 𝔰) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] 𝔰))
    (ht : dualFine_compatible H.ambientPair H'.ambientPair φ t)
    (htj : ∀ x : H'.q, t x.val = (j x).val) :
    dualFine_transport hs ht ⋙ Representations.restrictLieFunctor H'.q.incl
      H'.parabolic_inclusion H'.parabolic_adjoint ≅
    Representations.restrictLieFunctor H.q.incl H.parabolic_inclusion H.parabolic_adjoint ⋙
      dualFine_transport hs hj :=
  NatIso.ofComponents (fun X ↦ by
    refine Representations.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V)
      ⟨fun x v ↦ congrArg (fun z : ℂ ⊗[ℝ] 𝔰 ↦ X.action z v) (htj x),?_⟩
    let m := Representations.restrictLieFunctor H.q.incl H.parabolic_inclusion H.parabolic_adjoint
    have hm := Representations.restrictLieFunctor_coaction H.q.incl H.parabolic_inclusion
      H.parabolic_adjoint X
    have hr := Representations.restrictLieFunctor_coaction H'.q.incl H'.parabolic_inclusion
      H'.parabolic_adjoint ((dualFine_transport hs ht).obj X)
    have h₁ := pairCoordinateEquivalenceOfIso_coaction H.parabolicPair H'.parabolicPair
      hs φ j hj.1 hj.2 (m.obj X)
    have h₂ := pairCoordinateEquivalenceOfIso_coaction H.ambientPair H'.ambientPair
      hs φ t ht.1 ht.2 X
    exact coaction_square_of_eq (V := X.V)
      ((h₁.trans (congrArg (corestrictRationalComodule φ.toBialgHom.toCoalgHom) hm)).trans
        (hr.trans h₂).symm))
    (fun _ ↦ Representations.hom_ext rfl)

end ParabolicSquare

private theorem centralDualFine_parabolic_compatible :
    dualFine_compatible (originalGradedParabolicPair r c) (originalGradedParabolicPair r cᵈ)
      E (centralDualFineParabolicLie r μ) :=
  ⟨centralDualFineSubalgebra_inclusion r μ _ (fun _ ↦ rfl)
      (originalGradedParabolicPair_inclusion r c) (originalGradedParabolicPair_inclusion r cᵈ),
    centralDualFineSubalgebra_adjoint r μ _ (fun _ ↦ rfl)
      (originalGradedParabolicPair_adjoint r c) (originalGradedParabolicPair_adjoint r cᵈ)⟩

private def centralDualFine_normalizedParabolicIso (Z : Representations.{0} (Q₁).leviPair) :
    letI : (Q₁).leviPair.Presentation := (Q₁).leviPresentation
    letI : (Q₂).leviPair.Presentation := (Q₂).leviPresentation
    (U).functor.obj ((Q₁).normalizedParabolic Z) ≅ (Q₂).normalizedParabolic ((L).functor.obj Z) := by
  letI : (Q₁).leviPair.Presentation := (Q₁).leviPresentation
  letI : (Q₂).leviPair.Presentation := (Q₂).leviPresentation
  exact dualFine_normalizedParabolicIso Q₁ Q₂ hB₂ E (centralDualFineParabolicLie r μ)
    (centralDualFine_parabolic_compatible r μ) (centralDualFineLeviLie r μ)
    ⟨centralDualFineSubalgebra_inclusion r μ _ (fun _ ↦ rfl)
        (originalGradedLeviPair_inclusion r c) (originalGradedLeviPair_inclusion r cᵈ),
      centralDualFineSubalgebra_adjoint r μ _ (fun _ ↦ rfl)
        (originalGradedLeviPair_adjoint r c) (originalGradedLeviPair_adjoint r cᵈ)⟩
    (centralDualFine_determinant r μ hμ hc hcDual) Z
    (centralDualFine_projection r μ) (centralDualFine_radicalTrace r μ hμ hc hcDual)

private def centralDualFine_lieRestrictionSquare :
    (G).functor ⋙ Representations.restrictLieFunctor (Q₂).q.incl (Q₂).parabolic_inclusion (Q₂).parabolic_adjoint ≅
      Representations.restrictLieFunctor (Q₁).q.incl (Q₁).parabolic_inclusion (Q₁).parabolic_adjoint ⋙
        (U).functor :=
  dualFine_lieRestrictionSquare Q₁ Q₂ hB₂ E (centralDualFineParabolicLie r μ)
    (centralDualFine_parabolic_compatible r μ) T
    ⟨centralDualFineAmbient_inclusion r μ, centralDualFineAmbient_adjoint r μ⟩ (fun _ ↦ rfl)

-- The right adjoints of two restrictions are transported by the same equivalences.
private def dualFine_rightAdjointIso {D₁ D₂ H₁ H₂ : Type*}
    [Category* D₁] [Category* D₂] [Category* H₁] [Category* H₂]
    (e : D₁ ≌ D₂) (f : H₁ ≌ H₂)
    {j : D₁ ⥤ H₁} {j' : D₂ ⥤ H₂} {u : H₁ ⥤ D₁} {u' : H₂ ⥤ D₂}
    (a : j ⊣ u) (a' : j' ⊣ u') (h : e.functor ⋙ j' ≅ j ⋙ f.functor) :
    u ⋙ e.functor ≅ f.functor ⋙ u' := by
  let t : e.inverse ⋙ j ≅ j' ⋙ f.inverse :=
    Iso.isoCompInverse (H := f) (Functor.associator e.inverse j f.functor ≪≫
      Iso.inverseCompIso («G» := e) h.symm)
  exact ((e.symm.toAdjunction.comp a).ofNatIsoLeft t).rightAdjointUniq
    (a'.comp f.symm.toAdjunction)

private def centralDualFine_lieCoinductionIso :
    RationalCoinduction.lieCoinductionFunctor (Q₁).q (Q₁).ambientPair (Q₁).parabolicPair
        (Q₁).ambient_preservesBracket (Q₁).parabolic_adjoint (Q₁).parabolic_inclusion ⋙ (G).functor ≅
      (U).functor ⋙ RationalCoinduction.lieCoinductionFunctor (Q₂).q (Q₂).ambientPair (Q₂).parabolicPair
        (Q₂).ambient_preservesBracket (Q₂).parabolic_adjoint (Q₂).parabolic_inclusion :=
  dualFine_rightAdjointIso G U
    (RationalCoinduction.lieCoinductionAdjunction (Q₁).q (Q₁).ambientPair (Q₁).parabolicPair
      (Q₁).ambient_preservesBracket (Q₁).parabolic_adjoint (Q₁).parabolic_inclusion)
    (RationalCoinduction.lieCoinductionAdjunction (Q₂).q (Q₂).ambientPair (Q₂).parabolicPair
      (Q₂).ambient_preservesBracket (Q₂).parabolic_adjoint (Q₂).parabolic_inclusion)
    (centralDualFine_lieRestrictionSquare r μ hμ hc hcDual)

set_option maxHeartbeats 800000 in
private def centralDualFine_normalizedCoinducedIso (Z : Representations.{0} (Q₁).leviPair) :
    (G).functor.obj ((Q₁).normalizedCoinduced Z) ≅
      (Q₂).normalizedCoinduced ((L).functor.obj Z) := by
  let C := RationalCoinduction.lieCoinductionFunctor (Q₂).q (Q₂).ambientPair (Q₂).parabolicPair
    (Q₂).ambient_preservesBracket (Q₂).parabolic_adjoint (Q₂).parabolic_inclusion
  let e₁ := (centralDualFine_lieCoinductionIso r μ hμ hc hcDual).app ((Q₁).normalizedParabolic Z)
  let e₂ := C.mapIso (centralDualFine_normalizedParabolicIso r μ hμ hc hcDual Z)
  exact e₁ ≪≫ e₂

set_option maxHeartbeats 900000 in
/-- Transport of normalized middle-degree cohomological induction
through the ordered dual algebraic pair. -/
def centralDualFine_cohomologicalInductionIso (Z : Representations.{0} (Q₁).leviPair) :
    (F).obj ((Q₁).rightCohomologicalInduction (Q₁).degree Z) ≅
      (Q₂).rightCohomologicalInduction (Q₂).degree ((L).functor.obj Z) := by
  rw [centralDualFine_degree r μ hμ hc hcDual]
  let k := (Q₁).degree
  let Γ := Representations.zuckermanDerived (P₀).preservesBracket (Q₂).ambient_preservesBracket
    (bᵈ).toCoalgHom.toLinearMap k
  let e₁ := (centralDualFineDerivedIso r μ hμ hc hcDual k).app ((Q₁).normalizedCoinduced Z)
  let e₂ := Γ.mapIso (centralDualFine_normalizedCoinducedIso r μ hμ hc hcDual Z)
  exact e₁ ≪≫ e₂

/-- An equivalence of Harish-Chandra module categories preserves the
inclusion and quotient maps of a subquotient. -/
private theorem dualFine_subquotient_transport {D 𝔤 : Type}
    [CommRing D] [Bialgebra ℂ D] [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {R₁ : GKCoordinates D 𝔤} [R₁.Presentation] (u : Representations.{0} R₁ ≌ Representations.{0} R₁)
    {X Y X' Y' : Representations.{0} R₁} (he : u.functor.obj X ≅ X') (hf : Y' ≅ u.functor.obj Y)
    (h : Representations.IsSubquotient Y X) : Representations.IsSubquotient Y' X' := by
  obtain ⟨N, i, q, hi, hq⟩ := h
  letI : Mono i := Representations.mono_of_injective i hi
  letI : Epi q := Representations.epi_of_surjective q hq
  exact ⟨u.functor.obj N, u.functor.map i ≫ he.hom, u.functor.map q ≫ hf.inv,
    Representations.injective_of_mono _, Representations.surjective_of_epi _⟩

/-- Transport the actual selected subquotient, keeping its defining
maps and using the ordered-dual comparison only on the target. -/
theorem centralDualFine_globalSubquotient (Z : Representations.{0} (Q₁).leviPair)
    (Y : Representations.{0} P) (hY : GlobalInductionSubquotient Q₁ Z Y) :
    GlobalInductionSubquotient Q₂ ((L).functor.obj Z) ((centralDualFunctor r).obj Y) := by
  exact dualFine_subquotient_transport (centralDualOrderedEquivalence r)
    (centralDualFine_cohomologicalInductionIso r μ hμ hc hcDual Z) (centralDualOrderedModuleIso r Y) hY

private theorem centralDualObject_lowest_for_fine_pair
    (Y : HC.{0} (splitSymplecticPresentation r).pair) (δ : CompactType A₀)
    (hδ : (originalNativeCompactWeightData r).IsLowest
      (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ) :
    (originalNativeCompactWeightData r).IsLowest
      (ABPTV.inCoordinates (splitSymplecticPresentation r) (centralDualObject r Y)).coaction
      (centralDualCompactType δ) := by
  rw [centralDualObject_coaction]
  exact centralDualCompact_lowest r (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ hδ

/-- Uniqueness for the prescribed lowest type identifies the reflected
inducing module with the inducing module of the reflected representation. -/
theorem centralDualFine_selectedLeviIso (h23 : ABPTV.Theorem23Statement P₀)
    (Y : HC.{0} (splitSymplecticPresentation r).pair) (δ : CompactType A₀) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hwt : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (μ i : ℂ)))) :
    let I := originalContentBottomLayerInput r μ hμ hc Y δ hY hδ hwt
    let Y' := centralDualObject r Y
    let δ' := centralDualCompactType δ
    let I' := originalContentBottomLayerInput r (dualWeight μ) (dualWeight_antitone μ hμ) hcDual
      Y' δ' (centralDualObject_irreducible r Y hY)
      (centralDualObject_lowest_for_fine_pair r Y δ hδ)
      (centralDualCompact_highest_integral r δ μ hwt)
    let C' := originalContentBottomLayerCartan r (dualWeight μ) (dualWeight_antitone μ hμ) hcDual
    let Z := (L).functor.obj (I.selectedLevi h23).inducing
    InLeviAdmissiblePacket C' (I'.lambdaA - (Q₂).rhoU.comp C'.includeCompact) Z →
      Nonempty ((I'.selectedLevi h23).inducing ≅ Z) := by
  intro I Y' δ' I' C' M hM
  let W := I'.selectedLevi h23
  exact NestedNormalizedParabolicData.inducing_unique_of_packet C' I' W M hM (centralDualFine_globalSubquotient r μ hμ hc hcDual
      (I.selectedLevi h23).inducing (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) (I.selectedLevi h23).selected)

private theorem dualFine_leviCharacter_of_iso {D D' 𝔰 : Type}
    [CommRing D] [HopfAlgebra ℝ D] [CommRing D'] [HopfAlgebra ℂ D']
    [LieRing 𝔰] [LieAlgebra ℝ 𝔰] [FiniteDimensional ℝ 𝔰] [IsSemisimple ℝ 𝔰]
    [IsKilling ℂ (ℂ ⊗[ℝ] 𝔰)] {J : CartanPair D 𝔰} [J.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic J D') [Q.ambientPair.Presentation]
    {X Y : Representations.{0} Q.leviPair} (e : X ≅ Y) (lam : Module.Dual ℂ Q.C.h)
    (hY : Q.HasLeviInfinitesimalCharacter Y lam) : Q.HasLeviInfinitesimalCharacter X lam := by
  obtain ⟨p, hp, hχ⟩ := hY
  refine ⟨p, hp, hχ.of_injective (Representations.linearMap e.hom)
    (Representations.injective_of_mono e.hom) ?_⟩
  intro a v
  letI := X.envelopingModule
  letI := Y.envelopingModule
  exact (Representations.envelopingLinearMap (Representations.morphism_intertwines e.hom)).map_smul a v

/-- An infinitesimal character of the transported inducing module is
the character of the selected reflected inducing module. -/
theorem centralDualFine_selected_character (h23 : ABPTV.Theorem23Statement P₀)
    (Y : HC.{0} (splitSymplecticPresentation r).pair) (δ : CompactType A₀) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hwt : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (μ i : ℂ))))
    («λ» : Module.Dual ℂ (originalNativeFullCartan r)) :
    let I := originalContentBottomLayerInput r μ hμ hc Y δ hY hδ hwt
    let Y' := centralDualObject r Y
    let δ' := centralDualCompactType δ
    let I' := originalContentBottomLayerInput r (dualWeight μ) (dualWeight_antitone μ hμ) hcDual
      Y' δ' (centralDualObject_irreducible r Y hY)
      (centralDualObject_lowest_for_fine_pair r Y δ hδ)
      (centralDualCompact_highest_integral r δ μ hwt)
    let C' := originalContentBottomLayerCartan r (dualWeight μ) (dualWeight_antitone μ hμ) hcDual
    let Z := (L).functor.obj (I.selectedLevi h23).inducing
    InLeviAdmissiblePacket C' (I'.lambdaA - (Q₂).rhoU.comp C'.includeCompact) Z →
      (Q₂).HasLeviInfinitesimalCharacter Z «λ» →
      (Q₂).HasLeviInfinitesimalCharacter (I'.selectedLevi h23).inducing «λ» := by
  intro I Y' δ' I' C' Z hpacket hchar
  obtain ⟨e⟩ := centralDualFine_selectedLeviIso r μ hμ hc hcDual h23 Y δ hY hδ hwt hpacket
  exact dualFine_leviCharacter_of_iso Q₂ e «λ» hchar

/-- A chamber correction preserving the absolute grading labels carries
the restored character bound to the selected reflected inducing module. -/
theorem centralDualFine_selected_half_bound (h23 : ABPTV.Theorem23Statement P₀)
    (Y : HC.{0} (splitSymplecticPresentation r).pair) (δ : CompactType A₀) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hwt : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (μ i : ℂ))))
    («λ» : Module.Dual ℂ (originalNativeFullCartan r)) (ℓ : ℝ)
    (hlow : ∀ i, |c i| = 1 / 2 →
      |((originalNativeFullWeightBasis r).repr («λ» + (show Module.Dual ℂ (originalNativeFullCartan r) from (Q₁).rhoU)) i).re| ≤ ℓ) :
    let I := originalContentBottomLayerInput r μ hμ hc Y δ hY hδ hwt
    let Y' := centralDualObject r Y
    let δ' := centralDualCompactType δ
    let I' := originalContentBottomLayerInput r (dualWeight μ) (dualWeight_antitone μ hμ) hcDual
      Y' δ' (centralDualObject_irreducible r Y hY)
      (centralDualObject_lowest_for_fine_pair r Y δ hδ)
      (centralDualCompact_highest_integral r δ μ hwt)
    let C' := originalContentBottomLayerCartan r (dualWeight μ) (dualWeight_antitone μ hμ) hcDual
    let Z := (L).functor.obj (I.selectedLevi h23).inducing
    InLeviAdmissiblePacket C' (I'.lambdaA - (Q₂).rhoU.comp C'.includeCompact) Z →
    (∃ (ξ : Module.Dual ℂ (originalNativeFullCartan r)) (σ : Equiv.Perm (Fin r)),
      (Q₂).HasLeviInfinitesimalCharacter Z ξ ∧
      (∀ i, |cᵈ i| = |c (σ i)|) ∧
      ∀ i, |((originalNativeFullWeightBasis r).repr (ξ + (show Module.Dual ℂ (originalNativeFullCartan r) from (Q₂).rhoU)) i).re| =
        |((originalNativeFullWeightBasis r).repr («λ» + (show Module.Dual ℂ (originalNativeFullCartan r) from (Q₁).rhoU)) (σ i)).re|) →
    ∃ ξ : Module.Dual ℂ (originalNativeFullCartan r),
      (Q₂).HasLeviInfinitesimalCharacter (I'.selectedLevi h23).inducing ξ ∧
      ∀ i, |cᵈ i| = 1 / 2 →
        |((originalNativeFullWeightBasis r).repr (ξ + (show Module.Dual ℂ (originalNativeFullCartan r) from (Q₂).rhoU)) i).re| ≤ ℓ := by
  intro I Y' δ' I' C' Z hpacket hχ
  obtain ⟨ξ, σ, hχ', hcontent, hcoord⟩ := hχ
  refine ⟨ξ, centralDualFine_selected_character r μ hμ hc hcDual h23 
    Y δ hY hδ hwt ξ hpacket hχ', ?_⟩
  intro i hi
  rw [hcoord i]
  exact hlow (σ i) ((hcontent i).symm.trans hi)

end Fine

end ClassicalFPP.SectionFour
