import ExtensionTreeKernel
import ExtensionMissedSampling

/-! The fixed three-leaf star in the E07-2 impossibility result. -/
namespace TreeInference.Addressed.Star
open Finset Polynomial TreeInference.Sampling
noncomputable section

def unitLength (_ : Address) : ℝ := 1
theorem lengths_pos (x : Address) (_ : x≠[]) : 0<unitLength x := by norm_num [unitLength]

def leaves : Finset Address := {[0],[1],[2]}

def mass (t : ℝ) (x : Address) : ℝ := if x=[2] then t else (1-t)/2

theorem leaf_distance (a b : ℕ) :
    treePathLength unitLength [a] [b] = if a=b then 0 else 2 := by
  by_cases h : a=b
  · subst b;simp [treePathLength]
  · simp [treePathLength,pathEdges,List.inits,coordinate,List.cons_prefix_cons,h,Ne.symm h,unitLength]
    rw [show ({[a]} : Finset Address) ∪ {[b]} = {[a],[b]} by ext x;simp]
    simp [List.cons_prefix_cons,h,Ne.symm h]
    norm_num

private theorem leaf_kernel (a b c : ℕ) :
    kernelAt (metric unitLength lengths_pos) [a] [b] [c] =
      if a=b then 0 else if a=c ∨ b=c then 1 else 2/3 := by
  change 2*treePathLength unitLength [a] [b] /
    (treePathLength unitLength [a] [b]+treePathLength unitLength [b] [c]+
      treePathLength unitLength [c] [a]) = _
  simp only [leaf_distance]
  by_cases hab : a=b <;> by_cases hac : a=c <;> by_cases hbc : b=c <;> simp_all [eq_comm (a:=c) (b:=a)] <;> norm_num

private theorem leaf_descendants (a : ℕ) : descendants leaves [a] = if [a]∈leaves then {[a]} else ∅ := by
  ext x
  by_cases ha : [a]∈leaves
  · simp only [ha, ↓reduceIte,descendants,mem_filter,mem_singleton]
    constructor
    · rintro ⟨hx,hh⟩
      simp only [leaves,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> simp_all [List.cons_prefix_cons]
    · rintro rfl;exact ⟨ha,List.prefix_refl _⟩
  · simp only [ha,↓reduceIte,descendants,mem_filter,Finset.not_mem_empty,iff_false,not_and]
    intro hx hh
    simp only [leaves,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp_all [List.cons_prefix_cons,leaves]

private theorem leaf_balance (p : Address → ℝ) (a b : ℕ) (ha : [a]∈leaves) (hb : [b]∈leaves) :
    branchPairBalance p (branches leaves [a] [b]) =
      if a=b then 0 else splitBalance (p [a]) (p [b]) := by
  by_cases he : a=b
  · subst b;simp [branches,ha,splitPaths,branchPairBalance]
  · simp [branches,ha,hb,he,splitPaths,branchPairBalance,leaf_descendants,branchMass]

/-- Rational formula directly evaluated on the rooted address tree with three
unit edges and abundance ((1-t)/2,(1-t)/2,t). -/
theorem score_formula (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    1-score leaves unitLength lengths_pos (mass t) =
      2*t*(5+t)*(1-3*t)^2/(3*(1+t)^4) := by
  let a := (1-t)/2
  have ht0 : 0<t := ht.1
  have ht1 : t<1 := ht.2
  have ha : 0<a := by dsimp [a];linarith
  have hf : 0<a+t := by linarith
  have h₀ : ([0] : Address) ∈ leaves := by simp [leaves]
  have h₁ : ([1] : Address) ∈ leaves := by simp [leaves]
  have h₂ : ([2] : Address) ∈ leaves := by simp [leaves]
  have sum3 (f : Address → ℝ) :
      (∑ i∈leaves,f i) = f [0]+(f [1]+f [2]) := by norm_num [leaves]
  let β := splitBalance a t
  let X := a*a*(2*a+2/3*t)
  let Y := 2*a*t*(a+t+2/3*a)
  have hm₀ : mass t [0]=a := by norm_num [mass,a]
  have hm₁ : mass t [1]=a := by norm_num [mass,a]
  have hm₂ : mass t [2]=t := by simp [mass]
  have haa : splitBalance a a=1 := by unfold splitBalance;field_simp [ha.ne'];ring
  have hta : splitBalance t a=β := by dsimp [β,splitBalance];rw [add_comm t a];ring
  have hg : splitBalance a t=β := rfl
  have hW : tripleMean leaves (mass t) (kernelAt (metric unitLength lengths_pos)) = 2*(X+Y) := by
    simp only [tripleMean_as_sums,sum3,leaf_kernel,hm₀,hm₁,hm₂]
    norm_num
    dsimp [X,Y]
    ring
  have hN : tripleMean leaves (mass t) (fun i j k =>
      kernelAt (metric unitLength lengths_pos) i j k * branchPairBalance (mass t) (branches leaves i j))
      = 2*(X+Y*β) := by
    simp only [tripleMean_as_sums,sum3,leaf_kernel,
      leaf_balance _ _ _ h₀ h₀,leaf_balance _ _ _ h₀ h₁,leaf_balance _ _ _ h₀ h₂,
      leaf_balance _ _ _ h₁ h₀,leaf_balance _ _ _ h₁ h₁,leaf_balance _ _ _ h₁ h₂,
      leaf_balance _ _ _ h₂ h₀,leaf_balance _ _ _ h₂ h₁,leaf_balance _ _ _ h₂ h₂,
      hm₀,hm₁,hm₂,haa,hta,hg]
    norm_num
    dsimp only [X,Y]
    ring
  have hXY : 0<X+Y := by dsimp [X,Y];positivity
  change 1- _ / _ = _
  rw [hN,hW]
  have hclear : (2*(X+Y))≠0 := by positivity
  have hplus : 1+t≠0 := by positivity
  field_simp only [hclear,hplus,ne_of_gt (show (0:ℝ)<3 by norm_num),pow_ne_zero]
  dsimp only [X,Y,β,splitBalance]
  field_simp [hf.ne']
  dsimp [a]
  ring

private def samplingPolynomial (x : Address) : Polynomial ℝ :=
  if x=[2] then Polynomial.X else Polynomial.C (1/2)*(1-Polynomial.X)

theorem no_fixed_sample_unbiased (k : ℕ) (f : List Address→ℝ) :
    ¬ ∀ t∈Set.Ioo (0:ℝ) 1, draws leaves (mass t) k f = score leaves unitLength lengths_pos (mass t) := by
  intro unbiased
  apply no_unbiased_star_formula leaves samplingPolynomial k f
  intro t ht
  have he : (fun i => (samplingPolynomial i).eval t)=mass t := by
    funext i
    by_cases h : i=[2]
    · simp [samplingPolynomial,mass,h]
    · simp [samplingPolynomial,mass,h];ring
  rw [he,unbiased t ht]
  exact score_formula t ht

end
end TreeInference.Addressed.Star
