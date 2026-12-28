import ClassicalFPP.CompactNilradicalCochainRationalComparison
import ClassicalFPP.CompactRadicalLieComparison
import ClassicalFPP.CochainTensorCoefficients
import ClassicalFPP.RationalCochainArgumentChange

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.Comodule.tensor

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))
  (S : Type u) [AddCommGroup S] [Module ℂ S]

local notation "M" => Q.u.comap P.k.incl
local notation "N" => P.k.comap Q.u.incl
local notation "e" => Q.compactPositiveRadicalLieEquiv
local notation "cM" => Q.compactPositiveRadicalCoaction hC hB
local notation "cN" => Q.compactRadicalComodule hC hB
local notation "J" => Q.compactNilradicalComplexAtLevi hC hB Y
local notation "E" => Q.compactNilradicalCochainEval hC hB Y
local notation "A" => Y.coaction
local notation "ρM" => (Y.action.comp (M).incl).toLinearMap
local notation "ρN" => (Y.action.comp Q.compactRadicalCompactIncl).toLinearMap
local notation "bM" => (LieAlgebra.ad ℂ M).toLinearMap
local notation "bN" => (LieAlgebra.ad ℂ N).toLinearMap

/-- Evaluation of a tensor of a compact nilradical pair cochain with a
trivial nilradical coefficient, in the realization inside the nilradical. -/
def compactNilradicalTensorCochainEval (n : ℕ) :
    S ⊗[ℂ] ((J).term n).V ≃ₗ[ℂ] Cochain N (S ⊗[ℂ] Y.V) n :=
  (TensorProduct.congr (LinearEquiv.refl ℂ S) (E n)).trans
    ((tensorCochainEval n).trans
      (AlternatingMap.domLCongr ℂ (S ⊗[ℂ] Y.V) (Fin n) ℂ (e).toLinearEquiv.symm))

local notation "F" => Q.compactNilradicalTensorCochainEval hC hB Y S

theorem compactNilradicalTensorCochainEval_tmul (n : ℕ)
    (s : S) (f : ((J).term n).V) (x : Fin n → N) :
    F n (s ⊗ₜ[ℂ] f) x = s ⊗ₜ[ℂ] E n f (fun i ↦ e (x i)) := by
  change tensorCochainEval n
    (TensorProduct.congr (LinearEquiv.refl ℂ S) (E n) (s ⊗ₜ[ℂ] f))
    (fun i ↦ e (x i)) = _
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  exact tensorCochainEval_tmul n s (E n f) _

set_option maxHeartbeats 1300000 in
/-- The tensor-cochain identification intertwines the Chevalley–Eilenberg
differentials. -/
theorem compactNilradicalTensorCochainEval_d (n : ℕ) :
    let ρ := (LinearMap.lTensorHom S).comp ρN
    (F (n + 1)).toLinearMap.comp (((J).d n).lTensor S) =
      (differential ρ bN n).comp (F n).toLinearMap := by
  let ρ := (LinearMap.lTensorHom S).comp ρN
  apply TensorProduct.ext'
  intro s f
  let k := TensorProduct.mk ℂ S Y.V s
  have hs (m : ℕ) (g : ((J).term m).V) :
      F m (s ⊗ₜ[ℂ] g) =
        k.compAlternatingMap ((E m g).compLinearMap (e).toLinearEquiv.toLinearMap) := by
    apply AlternatingMap.ext
    intro v
    exact Q.compactNilradicalTensorCochainEval_tmul hC hB Y S m s g v
  have hbr (x y : N) : e (bN x y) = bM (e x) (e y) := (e).map_lie x y
  have ha (x : N) (v : Y.V) : k (ρM (e x) v) = ρ x (k v) :=
    (LinearMap.lTensor_tmul S (ρM (e x)) s v).symm
  have h := LieCochain.differential_natural ρ bN ρM bM
    (fun x y ↦ (lie_skew y x).symm) (fun x y ↦ (lie_skew y x).symm)
    (e).toLinearEquiv.toLinearMap k hbr ha (E n f)
  change F (n+1) (s ⊗ₜ[ℂ] ((J).d n) f) = differential ρ bN n (F n (s ⊗ₜ[ℂ] f))
  rw [hs, hs, Q.compactNilradicalCochainEval_d]
  exact h

variable (cS : TauCeti.Comodule ℂ B S)

set_option maxHeartbeats 1600000 in
/-- The tensor-cochain identification is equivariant for the rational
compact Levi group. -/
theorem compactNilradicalTensorCochainEval_colinear (n : ℕ) :
    let _ := cS
    let _ := ((J).term n).coaction
    let _ := A
    ((F n).toLinearMap.rTensor B).comp (tensor ℂ B S ((J).term n).V).coact =
      (cochainComodule (V := S ⊗[ℂ] Y.V) cN (tensor ℂ B S Y.V) hB n).coact.comp (F n).toLinearMap := by
  let _ := cS
  let _ := ((J).term n).coaction
  let _ := A
  letI : TauCeti.Comodule ℂ B (Cochain M Y.V n) := cochainComodule (V := Y.V) cM A hB n
  letI : TauCeti.Comodule ℂ B (Cochain M (S ⊗[ℂ] Y.V) n) :=
    cochainComodule (V := S ⊗[ℂ] Y.V) cM (tensor ℂ B S Y.V) hB n
  letI : TauCeti.Comodule ℂ B (Cochain N (S ⊗[ℂ] Y.V) n) :=
    cochainComodule (V := S ⊗[ℂ] Y.V) cN (tensor ℂ B S Y.V) hB n
  let E₁ : Hom ℂ B ((J).term n).V (Cochain M Y.V n) :=
    ⟨(E n).toLinearMap, Q.compactNilradicalCochainEval_colinear hC hB Y n⟩
  let E₂ : Hom ℂ B (S ⊗[ℂ] Cochain M Y.V n) (Cochain M (S ⊗[ℂ] Y.V) n) :=
    ⟨(tensorCochainEval n).toLinearMap, tensorCochainEval_colinear hB cM cS A n⟩
  let E₃ : Hom ℂ B (Cochain M (S ⊗[ℂ] Y.V) n) (Cochain N (S ⊗[ℂ] Y.V) n) :=
    ⟨(AlternatingMap.domLCongr ℂ (S ⊗[ℂ] Y.V) (Fin n) ℂ (e).toLinearEquiv.symm).toLinearMap,
      cochainDomLCongr_colinear hB cN cM (tensor ℂ B S Y.V)
        (e).toLinearEquiv (Q.compactPositiveRadicalLieEquiv_colinear hC hB) n⟩
  exact (E₃.comp (E₂.comp (Hom.tensorMap (Hom.id ℂ B S) E₁))).map_coact

end ClassicalFPP.ProperThetaStableParabolic
