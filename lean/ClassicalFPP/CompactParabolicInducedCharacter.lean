import ClassicalFPP.CompactNilradicalCentralProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedPBW

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The inducing vector space embeds in the balanced enveloping induction. -/
theorem compactLieInducedGenerator_injective {g V : Type*}
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [AddCommGroup V] [Module ℂ V]
    (A : LieSubalgebra ℂ g) (d : A →ₗ⁅ℂ⁆ Module.End ℂ V) :
    Function.Injective (compactLieInducedGenerator A d) := by
  obtain ⟨M, hM⟩ := A.toSubmodule.exists_isCompl
  obtain ⟨E, hE, _⟩ := exists_compactLieInduced_PBW_equiv A d M hM.symm
    (Module.finBasis ℂ M) (Module.finBasis ℂ A)
  have h (v : V) : E (compactLieInducedGenerator A d v) = Finsupp.single 0 v := by
    simpa only [Finsupp.toMultiset_zero, Multiset.sort_zero,
      TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_nil, one_smul] using hE 0 v
  intro u v huv
  have he := (h u).symm.trans ((congrArg E huv).trans (h v))
  simpa only [Finsupp.single_eq_same] using DFunLike.congr_fun he 0

namespace ProperThetaStableParabolic

universe u v
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {V : Type v} [AddCommGroup V] [Module ℂ V]

local notation "K" => P.k
local notation "L" => Q.l.comap P.k.incl
local notation "N" => Q.u.comap P.k.incl
local notation "A" => Q.q.comap P.k.incl
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "Z" => Subalgebra.center ℂ (U K)

/-- The inclusion of the compact Levi in the compact parabolic. -/
abbrev compactLeviIntoParabolic : L →ₗ⁅ℂ⁆ A :=
  LieSubalgebra.inclusion (fun _ hx ↦ Q.levi_le_parabolic hx)

theorem compactParabolicProjection_compactLevi (x : L) :
    Q.compactParabolicProjection (Q.compactLeviIntoParabolic x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun a : Q.l ↦ (a : ℂ ⊗[ℝ] g₀))
    (Q.projection_levis (compactIntersectionIncl (P := P) Q.l x))

private theorem compactParabolicProjection_radical (x : N) :
    Q.compactParabolicProjection ⟨x.val, Q.radical_le_parabolic x.property⟩ = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  let y : A := ⟨x.val, Q.radical_le_parabolic x.property⟩
  change (Q.projection (compactIntersectionIncl (P := P) Q.q y) : ℂ ⊗[ℝ] g₀) = 0
  exact congrArg (fun a : Q.l ↦ (a : ℂ ⊗[ℝ] g₀))
    ((Q.projection_kernel (compactIntersectionIncl (P := P) Q.q y)).mpr x.property)

private theorem compactParabolicInducedGenerator_levi
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (a : U L) (v : V) :
    let d₁ : A →ₗ⁅ℂ⁆ Module.End ℂ V := d.comp Q.compactParabolicProjection
    let j₁ := compactLieInducedGenerator (A) d₁
    let ρ : U L →ₐ[ℂ] Module.End ℂ V := UniversalEnvelopingAlgebra.lift ℂ d
    inc (L).incl a • j₁ v = j₁ (ρ a v) := by
  let dA := d.comp Q.compactParabolicProjection
  let j := compactLieInducedGenerator (A) dA
  have hi : (A).incl.comp Q.compactLeviIntoParabolic = (L).incl := LieHom.ext fun _ ↦ rfl
  have hd : (dA).comp Q.compactLeviIntoParabolic = d := by
    apply LieHom.ext
    intro x
    change d (Q.compactParabolicProjection (Q.compactLeviIntoParabolic x)) = d x
    rw [Q.compactParabolicProjection_compactLevi]
  have he : (UniversalEnvelopingAlgebra.lift ℂ dA).comp (inc Q.compactLeviIntoParabolic) =
      UniversalEnvelopingAlgebra.lift ℂ d := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change UniversalEnvelopingAlgebra.lift ℂ dA (inc Q.compactLeviIntoParabolic (ι x)) =
      UniversalEnvelopingAlgebra.lift ℂ d (ι x)
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,
      UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact DFunLike.congr_fun hd x
  have hb := compactLieInducedGenerator_balanced (A) (dA) (inc Q.compactLeviIntoParabolic a) v
  change ((inc (A).incl).comp (inc Q.compactLeviIntoParabolic)) a • j v =
    j (((UniversalEnvelopingAlgebra.lift ℂ dA).comp (inc Q.compactLeviIntoParabolic)) a v) at hb
  rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp, hi, he] at hb
  exact hb

/-- On an inducing vector inflated along the compact Levi projection,
a compact central element acts through its projected Levi element. -/
theorem compactParabolicInducedGenerator_center
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (z : Z) (v : V) :
    let d₁ : A →ₗ⁅ℂ⁆ Module.End ℂ V := d.comp Q.compactParabolicProjection
    let j₁ := compactLieInducedGenerator (A) d₁
    let ρ : U L →ₐ[ℂ] Module.End ℂ V := UniversalEnvelopingAlgebra.lift ℂ d
    z.val • j₁ v = j₁ (ρ (Q.compactInvariantCentralProjection z).val v) := by
  let dA := d.comp Q.compactParabolicProjection
  let j := compactLieInducedGenerator (A) dA
  have hz := Q.sub_compactInvariantCentralProjection_mem z
  have h (w : U K) (hw : w ∈ Submodule.span ℂ
      {a : U K | ∃ (x : N) (b : U K), a = b * ι (x : K)}) : w • j v = 0 := by
    refine Submodule.span_induction ?_ (zero_smul _ _) ?_ ?_ hw
    · rintro _ ⟨x, b, rfl⟩
      let y : A := ⟨x.val, Q.radical_le_parabolic x.property⟩
      have hy : ι (x : K) • j v = 0 := by
        change ι (y : K) • j v = 0
        rw [compactLieInducedGenerator_intertwines]
        change j (d (Q.compactParabolicProjection y) v) = 0
        rw [Q.compactParabolicProjection_radical x, map_zero, LinearMap.zero_apply, map_zero]
      rw [mul_smul, hy, smul_zero]
    · intro a b _ _ ha hb
      rw [add_smul, ha, hb, add_zero]
    · intro c a _ ha
      rw [smul_assoc, ha, smul_zero]
  have h0 := h _ hz
  rw [sub_smul, sub_eq_zero] at h0
  exact h0.trans (Q.compactParabolicInducedGenerator_levi d _ v)

end ProperThetaStableParabolic
end ClassicalFPP

