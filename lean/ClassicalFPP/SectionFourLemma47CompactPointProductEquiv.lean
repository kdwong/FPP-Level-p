import ClassicalFPP.ComplexPointHom
import ClassicalFPP.SectionFourLemma47CompactProductPoint
import ClassicalFPP.SectionFourLemma47ComplexPlaneSemidirect
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! The compact inducing group of complex points as a product of its actual factor groups. -/

noncomputable section

open Matrix WithConv LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct RingTheory.LinearMap

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "W" => Fin j ⊕ Fin b
local notation "O" => planeOrthogonalCoordinateAlgebra

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I₀ e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "C" => WithConv (B →ₐ[ℂ] ℂ)
local notation "S" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m

/-- The group of complex points of the product of the plane, line, and
residual compact factors. -/
abbrev Lemma47CompactFactorPoints (R j b m : ℕ) :=
  (Fin R → WithConv (O →ₐ[ℂ] ℂ)) ×
    (((Fin j ⊕ Fin b) → rootsOfUnity 2 ℂ) × WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ))

private def splitLinePointHom (i : W) : C →* rootsOfUnity 2 ℂ :=
  let c := lemma47SplitLineSign (n := n) (Z := Fin m) (J := J₀) I₀ e d hd he (.inr i)
  (RationalComodule.evaluateGroupLike c).codRestrict _ (fun p ↦ by
    rw [mem_rootsOfUnity']
    change (p.ofConv (c : B)) ^ 2 = 1
    rw [← map_pow, lemma47SplitLineSign_square I₀ e d hd he (.inr i), map_one])

/-- Each factor projection is a homomorphism of the complex point groups. -/
def lemma47SplitCompactProductPointHom : C →* Lemma47CompactFactorPoints R j b m :=
  let φ := MonoidHom.pi fun i : Fin R ↦ BialgHom.mapDomain
    (lemma47SplitPlaneCoordinate (n := n) (Z := Fin m) (J := J₀) I₀ e d hd he (.inl i) (Equiv.refl (Fin 2)))
  let ψ := MonoidHom.pi (splitLinePointHom (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he)
  φ.prod (ψ.prod (BialgHom.mapDomain
    (lemma47SplitResidualCoordinate (n := n) (m := m) (Z := Fin m) (J := J₀) I₀ e d hd he (Equiv.refl (Fin m)))))

local notation "π" => (lemma47SplitCompactProductPointHom (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he)

include e d hd he in
theorem lemma47SplitCompactProductPointHom_residual (p : C) :
    ((π p).2.2).ofConv = p.ofConv.comp
      (lemma47SplitResidualCoordinate (n := n) (m := m) (Z := Fin m) (J := J₀) I₀ e d hd he (Equiv.refl (Fin m))).toAlgHom := rfl

include e d hd he in
theorem lemma47SplitCompactProductPointHom_plane (p : C) (i : Fin R) :
    ((π p).1 i).ofConv = p.ofConv.comp
      (lemma47SplitPlaneCoordinate (n := n) (Z := Fin m) (J := J₀) I₀ e d hd he (.inl i) (Equiv.refl (Fin 2))).toAlgHom := rfl

include e d hd he in
theorem lemma47SplitCompactProductPointHom_line (p : C) (i : W) :
    ((π p).2.1 i).val.val = ((lemma47SplitCompactBlockPointsEquiv (T := ℂ) (Z := Fin m) (J := J₀)
      I₀ e d hd he p.ofConv).val.2 (.inr i)).val 0 0 :=
  lemma47SplitLineSign_point (n := n) (Z := Fin m) (J := J₀) I₀ e d hd he (.inr i) p.ofConv

include e d hd he in
theorem lemma47SplitCompactProductPointHom_probe (x : Lemma47CompactFactorPoints R j b m) :
    (π) (toConv (lemma47SplitCompactProductPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he
      x.2.2.ofConv (fun i ↦ (x.1 i).ofConv) (fun i ↦ (x.2.1 i).val.val)
      (fun i ↦ (mem_rootsOfUnity' 2 (x.2.1 i).val).mp (x.2.1 i).property))) = x := by
  let q := x.2.2.ofConv
  let p (i : Fin R) := (x.1 i).ofConv
  let s (i : W) := (x.2.1 i).val.val
  have hs (i : W) : s i ^ 2 = 1 := (mem_rootsOfUnity' 2 (x.2.1 i).val).mp (x.2.1 i).property
  let u := lemma47SplitCompactProductPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he q p s hs
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    apply WithConv.ofConv_injective
    exact lemma47SplitCompactProductPoint_plane (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he q p s hs i
  · funext i
    apply rootsOfUnity.coe_injective
    exact (lemma47SplitCompactProductPointHom_line e d hd he (toConv u) i).trans
      (lemma47SplitCompactProductPoint_line (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he q p s hs i)
  · apply WithConv.ofConv_injective
    exact lemma47SplitCompactProductPoint_residual (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he q p s hs

include e d hd he in
private theorem splitProduct_surjective : Function.Surjective (π) := by
  intro x
  exact ⟨_, lemma47SplitCompactProductPointHom_probe e d hd he x⟩

private theorem real_isotropic_real (X : Matrix (Fin 2) (Fin 2) ℂ) :
    planeIsotropicChange * (planeIsotropicChangeInverse * X * planeIsotropicChange) *
      planeIsotropicChangeInverse = X := by
  have h := mul_eq_one_comm.mp planeIsotropicChange_inverse_mul
  simp only [← Matrix.mul_assoc, h, Matrix.one_mul]
  rw [Matrix.mul_assoc, h, Matrix.mul_one]

include e d hd he in
private theorem splitProduct_injective : Function.Injective (π) := by
  intro p q h
  apply WithConv.ofConv_injective
  apply (lemma47SplitCompactBlockPointsEquiv (T := ℂ) (Z := Fin m) (J := J₀) I₀ e d hd he).injective
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    let φ := lemma47SplitResidualCoordinate (n := n) (m := m) (Z := Fin m) (J := J₀)
      I₀ e d hd he (Equiv.refl (Fin m))
    have hp := lemma47SplitResidualCoordinate_point I₀ e d hd he (Equiv.refl (Fin m)) p.ofConv
    have hq := lemma47SplitResidualCoordinate_point I₀ e d hd he (Equiv.refl (Fin m)) q.ofConv
    have heq : p.ofConv.comp φ.toAlgHom = q.ofConv.comp φ.toAlgHom :=
      congrArg (fun x : Lemma47CompactFactorPoints R j b m ↦ x.2.2.ofConv) h
    rw [heq] at hp
    have hMatrix := hp.symm.trans hq
    exact (symplecticCoordinateReindex (Equiv.refl (Fin m))).injective hMatrix
  · funext i
    apply Units.ext
    cases i with
    | inl i =>
      have heq : ((π p).1 i).ofConv = ((π q).1 i).ofConv :=
        congrArg (fun x : Lemma47CompactFactorPoints R j b m ↦ (x.1 i).ofConv) h
      have hX (x : C) := lemma47SplitPlaneCoordinate_point (Z := Fin m) (J := J₀)
        I₀ e d hd he (.inl i) (Equiv.refl (Fin 2)) x.ofConv
      have hl (x : C) : planeOrthogonalGenericMatrix.map ((π x).1 i).ofConv =
          planeIsotropicChangeInverse * (((lemma47SplitCompactBlockPointsEquiv (T := ℂ) (Z := Fin m)
            (J := J₀) I₀ e d hd he x.ofConv).val.2 (.inl i)).val) * planeIsotropicChange := by
        refine (hX x).trans ?_
        have hc := lemma47SplitPositiveCoefficients_map I₀ e d hd he x.ofConv (.inl i)
        exact congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦
          planeIsotropicChangeInverse * X * planeIsotropicChange) hc
      have hY := (hl p).symm.trans ((congrArg (fun a : O →ₐ[ℂ] ℂ ↦ planeOrthogonalGenericMatrix.map a) heq).trans (hl q))
      have hZ := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ planeIsotropicChange * X * planeIsotropicChangeInverse) hY
      simpa only [real_isotropic_real] using hZ
    | inr i =>
      apply Matrix.ext
      intro u v
      have hu : u = 0 := Subsingleton.elim _ _
      have hv : v = 0 := Subsingleton.elim _ _
      subst u
      subst v
      exact (lemma47SplitCompactProductPointHom_line e d hd he p i).symm.trans
        ((congrArg (fun x : Lemma47CompactFactorPoints R j b m ↦ (x.2.1 i).val.val) h).trans
          (lemma47SplitCompactProductPointHom_line e d hd he q i))

/-- The actual compact inducing group of complex points is isomorphic,
with the prescribed projections, to the product of the factor groups. -/
def lemma47SplitCompactPointProductEquiv : C ≃* Lemma47CompactFactorPoints R j b m :=
  MulEquiv.ofBijective (π) ⟨splitProduct_injective e d hd he, splitProduct_surjective e d hd he⟩

include e d hd he in
theorem lemma47SplitCompactPointProductEquiv_symm_apply (x : Lemma47CompactFactorPoints R j b m) :
    (lemma47SplitCompactPointProductEquiv (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he).symm x =
      toConv (lemma47SplitCompactProductPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he
        x.2.2.ofConv (fun i ↦ (x.1 i).ofConv) (fun i ↦ (x.2.1 i).val.val)
        (fun i ↦ (mem_rootsOfUnity' 2 (x.2.1 i).val).mp (x.2.1 i).property)) := by
  let f := lemma47SplitCompactPointProductEquiv (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he
  apply f.injective
  rw [f.apply_symm_apply]
  exact (lemma47SplitCompactProductPointHom_probe e d hd he x).symm

end ClassicalFPP.SectionFour
