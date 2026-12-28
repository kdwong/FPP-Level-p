import ClassicalFPP.CompactRelativeDualityTerm

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

open private quotientCongr quotientCongr_mkQ determinantChain_coaction
  from ClassicalFPP.CompactRelativeDualityTerm

universe u

variable {B g ι : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] [DecidableEq ι]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (Y : Representations.{u} P)
  (htrace : ∀ x : H, LinearMap.trace ℂ (g ⧸ H.toSubmodule) (quotientAdjointLieHom H x) = 0)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

local notation "W" => g ⧸ H.toSubmodule
local notation "topDegree" => Module.finrank ℂ (W)
local notation "Cq" => quotientAdjointComodule H P Q hi hB
local notation "Yt" => Representations.tensorProduct
  (compactRelativeDualDeterminant H P Q hP hi hB hinc hder htrace) Y hB
local notation "K" => compactPairRelativeChainComplex H P Q hP hi hB (Yt)
local notation "L" => relativePairCochainComplex H P Q hP hi hB hinc hder Y hQ

local notation "q" => H.toSubmodule.mkQ
local notation "E" => compactPairExteriorEquiv H P Q hP hi hB hinc hder (Yt) hQ
local notation "ρ" => Y.action.toLinearMap
local notation "F" => compactDeterminantCochainEquiv (Cq) Y.coaction hB D hD i₀ h₀ (m := topDegree) rfl
local notation "e" => compactRelativeDualityTerm H P Q hP hi hB hinc hder hQ Y htrace D hD i₀ h₀
local notation "HomRel" => relativePairCochainHomEquiv H P Q hP hi hB hinc hder Y
private abbrev bracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap

local notation "eqD" => determinantChain_coaction H P Q hP hi hB hinc hder Y htrace
local notation "Dq" => determinantCoefficientComodule (Cq) Y.coaction hB topDegree
set_option quotPrecheck false in
local notation "transport" => fun n : ℕ ↦
  homAlongCoaction (relativeExterior_coaction H P Q hP hi hB hinc hder n).symm
    (rfl : Y.coaction = Y.coaction)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Complementary contraction carries the actual relative compact boundary to
the signed relative coboundary. -/
theorem compactRelativeDuality_d (s : (W) →ₗ[ℂ] g) (hs : ∀ a, q (s a) = a)
    (hsEquiv : (s.rTensor B).comp (Cq).coact = P.adjoint.coact.comp s)
    (hzero : ∀ a, LinearMap.trace ℂ (W) (projectedBracket q s bracket a) = 0)
    {j k : ℕ} (hj : j + 1 + k = topDegree) (x : (K).X (j + 1)) :
    e (show j + (k + 1) = topDegree by omega) (((K).d (j + 1) j).hom x) =
      (-1 : ℂ) ^ (j + 1) • ((L).d k (k + 1)).hom (e hj x) := by
  let V := (Yt)
  let σ := V.action.toLinearMap
  let τ := σ.comp s
  let b := projectedBracket q s bracket
  have hsk (a a' : W) : b a' a = -b a a' :=
    projectedBracket_skew q s bracket (fun x y ↦ (lie_skew y x).symm) a a'
  have hq : ((q).rTensor B).comp P.adjoint.coact = (Cq).coact.comp q :=
    colinear_of_algebraicPoints hB (c := P.adjoint) (d := Cq) q
      (fun p z ↦ (atPoint_quotientAdjoint H P Q hi hB p z).symm)
  have ha (p : B →ₐ[ℂ] ℂ) (x y : g) :
      atPoint p P.adjoint (bracket x y) = bracket (atPoint p P.adjoint x) (atPoint p P.adjoint y) := by
    change atPoint p P.adjoint ⁅x, y⁆ = ⁅atPoint p P.adjoint x, atPoint p P.adjoint y⁆
    simpa only [atPointLieEquiv_apply] using (atPointLieEquiv p P.adjoint hP).map_lie x y
  have hev (p : B →ₐ[ℂ] ℂ) :=
    projectedAction_atPoint P.adjoint V.coaction σ bracket ha V.atPoint_action (Cq) q s hq hsEquiv p
  have hc : V.coaction = (Dq) := by
    refine (Representations.tensorProduct_coaction _ Y hB).trans ?_
    unfold compactRelativeDualDeterminant
    rw [Representations.coaction_ofCoefficients]
    rfl
  have hf (p : B →ₐ[ℂ] ℂ) (a : W) (u : V.V) :
      atPoint p (Dq) (τ a u) = τ (atPoint p (Cq) a) (atPoint p (Dq) u) := by
    erw [← hc]
    exact (hev p).2 a u
  let bd := compactDeterminantBoundary (Cq) Y.coaction hB b hsk (m := topDegree) τ
    (fun p ↦ (hev p).1) hf j
  let _ := rationalChainComodule (Cq) V.coaction (j + 1)
  let _ := rationalChainComodule (Cq) V.coaction j
  let R₁ := CompactHecke.coinvariantRelations B (Chains (W) V.V (j + 1))
  let proj := compactPairRelativeChainProjection H P Q hP hi hB V (j + 1)
  have hsurj : Function.Surjective (fun w : Chains g V.V (j + 1) ↦ (proj w : (K).X (j + 1))) :=
    compactPairRelativeChainProjection_surjective H P Q hP hi hB V (j + 1)
  obtain ⟨w, hw⟩ := hsurj x
  let z := quotientChainMap H.toSubmodule (j + 1) w
  have hz : E (j + 1) x = R₁.mkQ z :=
    (congrArg (E (j + 1)) hw.symm).trans
      (compactPairExteriorEquiv_projection H P Q hP hi hB hinc hder V hQ (j + 1) w)
  have hproj := compactPairExterior_projectedBoundary H P Q hP hi hB hinc hder V hQ s hs j z x hz
  have hz' := (congrArg (quotientCongr (eqD (j + 1))) hz).trans (quotientCongr_mkQ (eqD (j + 1)) z)
  have he : quotientCongr (eqD j) (E j (((K).d (j + 1) j).hom x)) = bd (quotientCongr (eqD (j + 1)) (E (j + 1) x)) := by
    have hr := (congrArg (quotientCongr (eqD j)) hproj).trans
      (quotientCongr_mkQ (eqD j) (boundary τ b j z))
    exact hr.trans (congrArg bd hz').symm
  let _ : TauCeti.Comodule ℂ B (⋀[ℂ]^k (W)) :=
    (relativeExteriorGKModule H P Q hP hi hB hinc hder k).coaction
  let _ : TauCeti.Comodule ℂ B (⋀[ℂ]^(k + 1) (W)) :=
    (relativeExteriorGKModule H P Q hP hi hB hinc hder (k + 1)).coaction
  let _ := Y.coaction
  let f := (transport) k (F hj (quotientCongr (eqD (j + 1)) (E (j + 1) x)))
  let f' := (transport) (k + 1) (F (show j + (k + 1) = topDegree by omega)
    (bd (quotientCongr (eqD (j + 1)) (E (j + 1) x))))
  have hdet := compactDeterminantCochain_boundary (Cq) Y.coaction hB D hD i₀ h₀
    ((ρ).comp s) b hsk (m := topDegree) rfl hj τ
    (compactRelativeDualDeterminant_projectedAction H P Q hP hi hB hinc hder Y htrace s hzero)
    (fun p ↦ (hev p).1) hf (quotientCongr (eqD (j + 1)) (E (j + 1) x))
  change f'.toLinearMap.compAlternatingMap (exteriorPower.ιMulti ℂ (k + 1)) =
    (-1 : ℂ)^(j + 1) • differential ((ρ).comp s) b k
      (f.toLinearMap.compAlternatingMap (exteriorPower.ιMulti ℂ k)) at hdet
  have hd : (L).d k (k + 1) = ModuleCat.ofHom
      (relativePairCochainDifferential H P Q hP hi hB hinc hder Y hQ k) :=
    CochainComplex.of_d
      (fun n ↦ ModuleCat.of ℂ (relativePairCochains H P Q hP hi hB hinc hder Y n))
      (fun n ↦ ModuleCat.ofHom (relativePairCochainDifferential H P Q hP hi hB hinc hder Y hQ n)) k
  rw [hd]
  change HomRel (k + 1) ((transport) (k + 1) (F (show j + (k + 1) = topDegree by omega)
      (quotientCongr (eqD j) (E j (((K).d (j + 1) j).hom x))))) =
    (-1 : ℂ)^(j + 1) • relativePairCochainDifferential H P Q hP hi hB hinc hder Y hQ k (HomRel k f)
  refine (congrArg (fun w ↦ HomRel (k + 1) ((transport) (k + 1)
    (F (show j + (k + 1) = topDegree by omega) w))) he).trans ?_
  apply relativePairCochain_ext_of_section H P Q hP hi hB hinc hder Y s hs
  intro v
  change f'.toLinearMap (exteriorPower.ιMulti ℂ (k + 1) (fun i ↦ q (s (v i)))) =
    (-1 : ℂ)^(j + 1) •
      (relativePairCochainDifferential H P Q hP hi hB hinc hder Y hQ k (HomRel k f)).val (fun i ↦ s (v i))
  rw [show (fun i ↦ q (s (v i))) = v from funext fun i ↦ hs (v i)]
  erw [relativePairCochain_projected_differential H P Q hP hi hB hinc hder Y hQ s hs k f v]
  exact congrArg (fun r : Cochain (W) Y.V (k + 1) ↦ r v) hdet

end ClassicalFPP.LieCochain
