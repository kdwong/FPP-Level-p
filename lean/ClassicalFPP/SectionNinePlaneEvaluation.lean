import ClassicalFPP.SectionNineEvenSeries
import ClassicalFPP.SectionNineReflection
import ClassicalFPP.SectionNineSigns

/-! The even orientation of the plane series, by evaluation on the
rotations of the coordinate planes. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open ABPTV

open RationalComodule

theorem eigenvalue_of_functional {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {T : Module.End ℂ V} {z : ℂ}
    (f : V → ℂ) (hf : ∀ v w, f (v - w) = f v - f w)
    (hs : ∀ (x : ℂ) v, f (x • v) = x * f v) (h : ∀ v, f (T v) = z * f v)
    {v : V} (hv : f v ≠ 0) : T.eigenspace z ≠ ⊥ := by
  intro h₀
  rw [Module.End.eigenspace_def] at h₀
  let S := T - z • (1 : Module.End ℂ V)
  have hi : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot]
    exact h₀
  obtain ⟨w,rfl⟩ := (LinearMap.injective_iff_surjective.mp hi) v
  apply hv
  change f (T w - z • w) = 0
  rw [hf,h,hs,sub_self]

variable {A₀ g₀ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) {m N : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {μ τ : Fin N → ℕ}

namespace TypeBD.Matrices
variable (M : Matrices D (m+1) false)
open Rows TypeC
attribute [local instance 100] LieRing.ofAssociativeRing

def signed (s : Signs (m+1)) := M.q.symm s.val

include C in
theorem even_representation [FiniteDimensional ℂ V] (ρ : P.k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (s : Signs (m+1)) :
    ∃ U : (Module.End ℂ V)ˣ, ρ (M.signed s).val * (U : Module.End ℂ V) =
      (U : Module.End ℂ V) * ρ M.ones.val := by
  induction s using (measure (fun x : Signs (m+1) ↦ (Signs.negatives x).card)).wf.induction with
  | h s ih =>
    by_cases hs : ∀ i, s.val i = 1
    · have he : M.signed s = M.ones := congrArg M.q.symm (funext hs)
      exact ⟨1,by simp [he]⟩
    obtain ⟨t,a,b,hab,hlt,hst⟩ := Signs.reduce s hs
    obtain ⟨U,hU⟩ := ih t hlt
    obtain ⟨W,hW⟩ := M.reflect_sum C ρ hab (M.signed t) (M.signed s)
      (by simpa only [signed, LinearEquiv.apply_symm_apply] using hst)
    refine ⟨W*U,?_⟩
    rw [Units.val_mul,← mul_assoc,hW,mul_assoc,hU,mul_assoc]

/-- The compact evaluation of a constituent in the tensor product of
the inducing plane representations. Only the action of the rotations
on its coordinates is prescribed. -/
def PlaneEvaluation (ℓ : Fin (m+1) → ℕ) (δ : CompactType A₀) : Prop :=
  let T := P.compactTypePairLift C.ambientPoints δ
  ∃ F : T.V →ₗ[ℂ] Signs (m+1) → (Fin (m+1) → ℕ) → ℂ,
    F ≠ 0 ∧ ∀ (H : D.h) v s b,
      F (T.action H.val v) s b =
        (∑ i, (M.q H i * s.val i) * ((ℓ i : ℂ) + 2 * b i)) * F v s b

theorem support_of_evaluation {ℓ : Fin (m+1) → ℕ} {c : RationalRepresentation A₀ V}
    (he : ∀ δ : CompactType A₀, δ.Occurs c → M.PlaneEvaluation C ℓ δ) :
    M.SeriesSupport C ℓ c := by
  intro δ hδ
  let T := P.compactTypePairLift C.ambientPoints δ
  obtain ⟨F,hF,hd⟩ := he δ hδ
  obtain ⟨v,s,b,hv⟩ : ∃ v s b, F v s b ≠ 0 := by
    by_contra! hz
    exact hF (LinearMap.ext fun v ↦ funext fun s ↦ funext (hz v s))
  haveI : FiniteDimensional ℂ T.V := by
    change FiniteDimensional ℂ (ULift.{0} (Fin δ.dim → ℂ))
    infer_instance
  obtain ⟨U,hU⟩ := M.even_representation C T.action s
  let J : Module.End ℂ T.V := U
  have hu : Function.Surjective J := by
    intro y
    refine ⟨(↑(U⁻¹) : Module.End ℂ T.V) y,?_⟩
    change (U : Module.End ℂ T.V) ((↑(U⁻¹) : Module.End ℂ T.V) y) = y
    rw [← Module.End.mul_apply, Units.mul_inv]
    rfl
  obtain ⟨u,hu⟩ := hu v
  refine ⟨b,?_⟩
  apply eigenvalue_of_functional (v := u) (fun w ↦ F (J w) s b)
  · intro x y
    exact congrFun (congrFun (map_sub (F.comp J) x y) s) b
  · intro z x
    exact congrFun (congrFun (map_smul (F.comp J) z x) s) b
  · intro w
    have hw : J (T.action M.ones.val w) = T.action (M.signed s).val (J w) :=
      LinearMap.congr_fun hU.symm w
    rw [hw,hd]
    simp only [signed,LinearEquiv.apply_symm_apply,s.property.1,one_mul]
  rwa [hu]

end TypeBD.Matrices
end ClassicalFPP.SectionNine
