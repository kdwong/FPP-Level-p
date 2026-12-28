import ClassicalFPP.TopTransverseCochainExtension
import ClassicalFPP.CochainCoefficientExactness
import ClassicalFPP.RationalCochainCoefficientChange

noncomputable section

set_option quotPrecheck false

open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {N L V W K : Type*} [AddCommGroup N] [Module ℂ N]
  [AddCommGroup L] [Module ℂ L] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup K] [Module ℂ K]

/-- A coefficient morphism acts on mixed cochains by postcomposition
on the values of the transverse exterior argument. -/
abbrev mixedCochainPostcompose (f : V →ₗ[ℂ] W) (n : ℕ) :
    Cochain N (L →ₗ[ℂ] V) n →ₗ[ℂ] Cochain N (L →ₗ[ℂ] W) n :=
  (LinearMap.compRight ℂ f).compAlternatingMapₗ ℂ

theorem mixedCochainPostcompose_surjective (p : V →ₗ[ℂ] W)
    (hp : Function.Surjective p) (n : ℕ) :
    Function.Surjective (mixedCochainPostcompose (N := N) (L := L) p n) := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  apply cochainPostcompose_surjective
  intro f
  refine ⟨s.comp f, LinearMap.ext fun v ↦ ?_⟩
  exact LinearMap.congr_fun hs (f v)

theorem mixedCochainPostcompose_injective (i : K →ₗ[ℂ] V)
    (hi : Function.Injective i) (n : ℕ) :
    Function.Injective (mixedCochainPostcompose (N := N) (L := L) i n) := by
  intro f g h
  apply AlternatingMap.ext
  intro v
  apply LinearMap.ext
  intro t
  exact hi (LinearMap.congr_fun (AlternatingMap.congr_fun h v) t)

theorem mixedCochainPostcompose_exact (i : K →ₗ[ℂ] V) (p : V →ₗ[ℂ] W)
    (hi : Function.Injective i) (hex : Function.Exact i p) (n : ℕ) :
    Function.Exact (mixedCochainPostcompose (N := N) (L := L) i n)
      (mixedCochainPostcompose (N := N) (L := L) p n) := by
  have hcomp : Function.Exact (LinearMap.compRight (M := L) ℂ i)
      (LinearMap.compRight (M := L) ℂ p) := by
    intro f
    constructor
    · intro hf
      let e := LinearEquiv.ofInjective i hi
      let g := f.codRestrict i.range (fun v ↦ (hex (f v)).mp (LinearMap.congr_fun hf v))
      refine ⟨e.symm.toLinearMap.comp g, LinearMap.ext fun v ↦ ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply (g v))
    · rintro ⟨g, rfl⟩
      apply LinearMap.ext
      intro v
      exact (hex (i (g v))).mpr ⟨g v, rfl⟩
  exact cochainPostcompose_exact _ _ (fun f g h ↦ LinearMap.ext fun t ↦ hi
    (LinearMap.congr_fun h t)) hcomp n

end ClassicalFPP.LieCochain

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (hB : AlgebraicPointsSeparate B)

local notation "N" => P.k.comap Q.u.incl
local notation "T" => ↥(Q.u) ⧸ (P.k.comap Q.u.incl).toSubmodule
local notation "R" => Q.noncompactRadicalDegree
local notation "L" => (⋀[ℂ]^R T)
/-- The alternating cochain of the full nilradical obtained by extension
from the highest transverse filtration term. -/
abbrev extendTransverseCochain (X : Representations.{u} Q.ambientPair) (n : ℕ) :
    Cochain N (L →ₗ[ℂ] X.V) n →ₗ[ℂ] Cochain Q.u X.V (n + R) :=
  (Q.nilradicalCochainEval hB X (n + R)).toLinearMap.comp
    (Q.topTransverseCochainExtension hB X n)

set_option maxHeartbeats 1200000 in
theorem extendTransverseCochain_postcompose {X Y : Representations.{u} Q.ambientPair}
    (p : X.V →ₗ[ℂ] Y.V) (n : ℕ) (f : Cochain N (L →ₗ[ℂ] X.V) n) :
    p.compAlternatingMap (Q.extendTransverseCochain hB X n f) =
      Q.extendTransverseCochain hB Y n (mixedCochainPostcompose p n f) := by
  let x := Q.extendTransverseCochain hB X n f
  have hx : x ∈ transverseCochainFiltration (N).toSubmodule (n + R) R :=
    Q.topTransverseCochainExtension_mem hB X n f
  let y := p.compAlternatingMap x
  let F := Q.nilradicalCochainFiltration hB Y (n + R) R
  let e := Q.nilradicalCochainEval hB Y (n + R)
  let g := mixedCochainPostcompose p n f
  have hy : e.symm y ∈ F := by
    change e (e.symm y) ∈ transverseCochainFiltration (N).toSubmodule (n + R) R
    rw [e.apply_symm_apply]
    intro v hv
    exact (congrArg p (hx v hv)).trans (map_zero p)
  let z : F := ⟨e.symm y, hy⟩
  let m : Cochain Q.u Y.V (n + R) →ₗ[ℂ] Cochain N (L →ₗ[ℂ] Y.V) n :=
    mixedCochainRestriction (V := Y.V) (N).incl.toLinearMap Q.transverseRadicalSection n R
  let eF : F ≃ₗ[ℂ] Cochain N (L →ₗ[ℂ] Y.V) n :=
    Q.topTransverseCochainEquiv hB Y n
  have hm : m y = g := by
    apply AlternatingMap.ext
    intro v
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    change mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection n R
      y v (exteriorPower.ιMulti ℂ R w) = p (f v (exteriorPower.ιMulti ℂ R w))
    rw [mixedCochainRestriction_apply]
    change p (x (Fin.append ((N).incl ∘ v) (Q.transverseRadicalSection ∘ w))) = _
    exact congrArg p ((mixedCochainRestriction_apply (N).incl.toLinearMap
      Q.transverseRadicalSection n R x v w).symm.trans
      (congrArg (fun z : Cochain N (L →ₗ[ℂ] X.V) n ↦ z v (exteriorPower.ιMulti ℂ R w))
        (Q.topTransverseCochainExtension_restrict hB X n f)))
  have hy' : e z.val = y := e.apply_symm_apply y
  have hz : eF z = m (e z.val) := rfl
  have hF : eF z = g := hz.trans ((congrArg m hy').trans hm)
  have he : z = eF.symm g := eF.injective (hF.trans (eF.apply_symm_apply g).symm)
  have he' : e z.val = e (eF.symm g).val := congrArg (fun w : F ↦ e w.val) he
  exact hy'.symm.trans he'

omit hB in
set_option maxHeartbeats 650000 in
/-- A coefficient map commuting with the compact nilradical acts by a
cochain map on the complex with the transverse determinant coefficient. -/
theorem compactRadicalDifferential_postcompose {X Y : Representations.{u} Q.ambientPair}
    (p : X.V →ₗ[ℂ] Y.V) (hp : ∀ (x : N) v,
      p (X.action (Q.u.incl x) v) = Y.action (Q.u.incl x) (p v))
    (n : ℕ) (f : Cochain N (L →ₗ[ℂ] X.V) n) :
    mixedCochainPostcompose p (n + 1)
        (differential (Q.compactRadicalCochainCoefficient X R).toLinearMap
          (LieAlgebra.ad ℂ N).toLinearMap n f) =
      differential (Q.compactRadicalCochainCoefficient Y R).toLinearMap
        (LieAlgebra.ad ℂ N).toLinearMap n (mixedCochainPostcompose p n f) := by
  refine differential_postcompose _ _ _ (fun x y ↦ (lie_skew y x).symm)
    (LinearMap.compRight ℂ p) ?_ n f
  intro x F
  apply LinearMap.ext
  intro t
  change p (Q.compactRadicalCochainCoefficient X R x F t) =
    Q.compactRadicalCochainCoefficient Y R x (p.comp F) t
  have hX := Q.compactRadicalCochainCoefficient_top_apply X x F t
  have hY := Q.compactRadicalCochainCoefficient_top_apply Y x (p.comp F) t
  exact (congrArg p hX).trans ((hp x (F t)).trans hY.symm)

end ClassicalFPP.ProperThetaStableParabolic
