import SharedGK.Modules.Basic
import AlgebraicFPP.TraceMultiplicityIndex

/-! The multiplicity forms of §9.2, with the character on the distinguished
factor restored. Vogan's Proposition 10.2(b) concerns the full Levi module.
The other factors contribute their one-dimensional lowest types, as in
Vogan, Definition 7.6 and Corollary 9.4. -/

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups
open Representation.IntertwiningMap (toLinearMapl)
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionNine
open ABPTV

variable {G K U V W : Type} [Group G] [Group K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {d : ℕ} {τ : Representation ℂ G (Fin d → ℂ)} {ω : Representation ℂ K (Fin d → ℂ)}
  {π : Representation ℂ G U} {ρ : Representation ℂ K V} {γ : Representation ℂ K W}
  {H : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ} {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
  {D : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}

/-- The active factor has compact group $G$. The tensor product $C$ of
its vectors with those of the other factors lies in the representation of
the compact Levi $K$. The character $χ$ restores the angular or sign
character. The vector $w$ spans the lowest line of the other factors,
with character $ψ$. We use the coordinates of $τ$ for the Levi type $ω$. -/
theorem negativeIndexAtLeast_levi
    (p : K →* G) (χ ψ : K → ℂ) (C : U →ₗ[ℂ] W →ₗ[ℂ] V)
    (ht : ∀ k x y, ρ k (C x y) = χ k • C (π (p k) x) (γ k y))
    (hw : ∀ k u, ω k u = (χ k * ψ k) • τ (p k) u)
    (w : W) (hline : ∀ k, γ k w = ψ k • w) (hp : 0 < (D w w).re)
    {a : ℝ} (ha : 0 < a)
    (hB : ∀ x y, (B (C x y) (C x y)).re = a * (D y y).re * (H x x).re)
    {r : ℕ} (hr : NegativeIndexAtLeast H π τ r) :
    NegativeIndexAtLeast B ρ ω r := by
  let j : U →ₗ[ℂ] V := C.flip w
  let T : τ.IntertwiningMap π →ₗ[ℂ] ω.IntertwiningMap ρ :=
    { toFun := fun f ↦ ⟨j.comp f.toLinearMap, fun k ↦ LinearMap.ext fun u ↦ by
        change j (f.toLinearMap (ω k u)) = ρ k (C (f.toLinearMap u) w)
        have he : f.toLinearMap (τ (p k) u) = π (p k) (f.toLinearMap u) :=
          LinearMap.congr_fun (f.isIntertwining' (p k)) u
        rw [hw, map_smul, he, map_smul, ht, hline, map_smul, smul_smul]
        rfl⟩
      map_add' := by
        intro f g
        ext : 1
        apply LinearMap.ext
        intro u
        exact map_add j (f u) (g u)
      map_smul' := by
        intro c f
        ext : 1
        apply LinearMap.ext
        intro u
        exact map_smul j c (f u) }
  have he (f : τ.IntertwiningMap π) :
      traceValue B (T f) = a * (D w w).re * traceValue H f := by
    rw [traceValue, traceValue, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hB (f (Pi.single i 1)) w
  obtain ⟨f, hf⟩ := hr
  refine ⟨T.comp f, fun x hx ↦ ?_⟩
  rw [LinearMap.comp_apply, he]
  exact mul_neg_of_pos_of_neg (mul_pos ha hp) (hf x hx)

variable {L X : Type} [Group L] [AddCommGroup X] [Module ℂ X]
  {n : ℕ} {δ : Representation ℂ L (Fin n → ℂ)} {σ : Representation ℂ L X}
  {A : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ}
  {b : ω.IntertwiningMap ρ →ₗ⋆[ℂ] ω.IntertwiningMap ρ →ₗ[ℂ] ℂ}
  {m : δ.IntertwiningMap σ →ₗ⋆[ℂ] δ.IntertwiningMap σ →ₗ[ℂ] ℂ}

/-- Proposition 9.2, p. 65. For corresponding types in the sense of
Vogan, Definition 9.3 and Corollary 9.4, the premise $h_V$ is exactly
the inequality of negative indices in Proposition 10.2(b). The conclusion
compares the ambient module with the untwisted spherical factor. -/
theorem negativeIndexAtLeast_of_vogan
    [Nontrivial (Fin d → ℂ)] [Nontrivial (Fin n → ℂ)]
    [FiniteDimensional ℂ (ω.IntertwiningMap ρ)] [FiniteDimensional ℂ (δ.IntertwiningMap σ)]
    (hb : IsMultiplicityForm (toLinearMapl ω ρ) B b)
    (hm : IsMultiplicityForm (toLinearMapl δ σ) A m)
    (hV : (inertia b ⊤).2 ≤ (inertia m ⊤).2)
    (p : K →* G) (χ ψ : K → ℂ) (C : U →ₗ[ℂ] W →ₗ[ℂ] V)
    (ht : ∀ k x y, ρ k (C x y) = χ k • C (π (p k) x) (γ k y))
    (hw : ∀ k u, ω k u = (χ k * ψ k) • τ (p k) u)
    (w : W) (hline : ∀ k, γ k w = ψ k • w) (hp : 0 < (D w w).re)
    {a : ℝ} (ha : 0 < a)
    (hB : ∀ x y, (B (C x y) (C x y)).re = a * (D y y).re * (H x x).re) :
    ∀ r, NegativeIndexAtLeast H π τ r → NegativeIndexAtLeast A σ δ r := by
  intro r hr
  have hr' := negativeIndexAtLeast_levi p χ ψ C ht hw w hline hp ha hB hr
  exact (negativeIndexAtLeast_iff hm r).2 (((negativeIndexAtLeast_iff hb r).1 hr').trans hV)

#print axioms negativeIndexAtLeast_levi
#print axioms negativeIndexAtLeast_of_vogan

end ClassicalFPP.SectionNine
