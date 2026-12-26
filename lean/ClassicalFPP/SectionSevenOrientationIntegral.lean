import ClassicalFPP.SectionSevenParity
import ClassicalFPP.SectionThreeIntegralNaturality

/-! Naturality of the two orientation spaces for ordinary
intertwining integrals and their regular specializations. -/

noncomputable section
open Module Representation MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionSeven.Orientation

variable {G P U V W Z Ω : Type*} [Group G] [Group P]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  (χ : G →* ℤˣ)

/-- Evaluation at g of the induced orientation. The inducing
representation and the evaluation map may vary with the parameter. -/
def Induces (E : G → U →ₗ[ℂ] V) (T : End ℂ V) (R : End ℂ U) : Prop :=
  ∀ g u, E g (R u) = signValue (χ g) • T (E g u)

theorem induces_sections (p : P →* G) (σ : Representation ℂ P V)
    (T : Orientation (χ.comp p) σ) :
    Induces χ (fun g ↦ (LinearMap.proj g).comp (coindV p σ).subtype)
      T.op (onSections p σ T).op := fun _ _ ↦ rfl

variable [MeasurableSpace Ω] (μ : Measure Ω)
  {T : End ℂ V} {S : End ℂ Z} {R : End ℂ U} {D : End ℂ W}
  (E : ℝ → G → U →ₗ[ℂ] V) (F : ℂ → G → W →ₗ[ℂ] Z)
  (hE : ∀ s, Induces χ (E s) T R) (hF : ∀ s, Induces χ (F s) S D)
  (w : Ω → G) (hw : ∀ n, χ (w n) = 1)
  (L : ℝ → Ω → V →ₗ[ℂ] Z) (hL : ∀ s n v, L s n (T v) = S (L s n v))
  (A : ℂ → U →ₗ[ℂ] W)
  (hint : ∀ s : ℝ, 0 < s → ∀ (g : G) (φ : Dual ℂ Z) u,
    φ (F s g (A s u)) = ∫ n, φ (L s n (E s (w n * g) u)) ∂μ)

include hE hF hw hL hint in
theorem compatible (s : ℝ) (hs : 0 < s) (g : G) (φ : Dual ℂ Z) (u : U) :
    φ (F s g (A s (R u))) = φ (F s g (D (A s u))) := by
  let ψ := φ.comp (signValue (χ g) • S)
  have e : φ (F s g (D (A s u))) = ψ (F s g (A s u)) := by
    rw [hF _ g]
    rfl
  rw [e, hint s hs, hint s hs]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro n
  dsimp only
  rw [hE s _ u, map_mul, hw, one_mul, map_smul, hL]
  rfl

include hE hF hw hL hint in
/-- A scalar normalization is absorbed in L. The determinant of
the product of a plane permutation and a unipotent element is
positive. The conclusion includes the equal-parameter point
whenever the two families are regular there. -/
theorem preserves (mer : ∀ g (φ : Dual ℂ Z) u,
    MeromorphicOn (fun s ↦ φ (F s g (A s u))) Set.univ)
    (z : ℂ) (reg : ∀ g (φ : Dual ℂ Z) u,
      ContinuousAt (fun s ↦ φ (F s g (A s u))) z)
    (sep : ∀ a b, (∀ g, F z g a = F z g b) → a = b)
    {ε : ℂ} {u : U} (hu : u ∈ R.eigenspace ε) :
    A z u ∈ D.eigenspace ε := by
  rw [End.mem_eigenspace_iff] at hu ⊢
  suffices h : A z (R u) = D (A z u) by rw [← h, hu, map_smul]
  apply sep
  intro g
  apply (Module.Free.chooseBasis ℂ Z).eval_injective
  apply LinearMap.ext
  intro φ
  let ψ := φ.comp (signValue (χ g) • S)
  have h := SectionThree.meromorphic_naturality_at_regular R (LinearMap.id (R := ℂ) (M := ℂ))
    (fun s ↦ (φ.comp (F s g)).comp (A s)) (fun s ↦ (ψ.comp (F s g)).comp (A s))
    (fun v ↦ mer g φ (R v)) (fun v ↦ mer g ψ v)
    (fun s hs v ↦ by
      have he := compatible χ μ E F hE hF w hw L hL A hint s hs g φ v
      rw [hF _ g] at he
      exact he)
    z u (reg g φ (R u)) (reg g ψ u)
  change φ (F z g (A z (R u))) = φ (F z g (D (A z u)))
  rw [hF _ g]
  exact h

end ClassicalFPP.SectionSeven.Orientation
