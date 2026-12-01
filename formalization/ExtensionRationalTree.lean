import ExtensionTreeKernel

/-! Exact rational evaluation of the E07-2 score on finite address trees. -/
namespace TreeInference.Addressed.RationalTree
open Finset

def distance (l : Address→ℚ) (x y : Address) : ℚ :=
  ∑ e∈pathEdges x ∪ pathEdges y,
    |(if e <+: x then l e else 0)-(if e <+: y then l e else 0)|

def kernel (l : Address→ℚ) (x y z : Address) : ℚ :=
  2*distance l x y/(distance l x y+distance l y z+distance l z x)

def balance (p : Address→ℚ) (b : BranchPair Address) : ℚ :=
  match b with
  | none => 0
  | some (u,v) =>
    let a := ∑ i∈u,p i
    let c := ∑ i∈v,p i
    4*a*c/(a+c)^2

def mean (s : Finset Address) (p : Address→ℚ) (f : Address→Address→Address→ℚ) : ℚ :=
  ∑ x∈s, ∑ y∈s, ∑ z∈s, p x*p y*p z*f x y z

def evaluate (s : Finset Address) (l p : Address→ℚ) :=
  mean s p (fun x y z => kernel l x y z*balance p (branches s x y)) / mean s p (kernel l)

theorem cast_distance (l : Address→ℚ) (x y : Address) :
    (distance l x y : ℝ)=treePathLength (fun i => (l i:ℝ)) x y := by
  simp only [distance,treePathLength,coordinate,Rat.cast_sum,Rat.cast_abs,Rat.cast_sub]
  apply sum_congr rfl
  intro e he
  split_ifs <;> simp

theorem cast_kernel (l : Address→ℚ) (hl : ∀ e, e≠[] → 0<(l e:ℝ)) (x y z : Address) :
    (kernel l x y z : ℝ)=kernelAt (metric _ hl) x y z := by
  change _=2*treePathLength _ x y/(treePathLength _ x y+treePathLength _ y z+treePathLength _ z x)
  simp [kernel,cast_distance]

theorem cast_balance (p : Address→ℚ) (b : BranchPair Address) :
    (balance p b : ℝ) = branchPairBalance (fun i => (p i:ℝ)) b := by
  cases b with
  | none => simp [balance,branchPairBalance]
  | some b =>
    obtain ⟨u,v⟩ := b
    simp [balance,branchPairBalance,branchMass,splitBalance]

theorem cast_mean (s : Finset Address) (p : Address→ℚ) (f : Address→Address→Address→ℚ) :
    (mean s p f : ℝ)=tripleMean s (fun i => (p i:ℝ)) (fun x y z => (f x y z:ℝ)) := by
  simp [mean,tripleMean_as_sums]

theorem exact_score (s : Finset Address) (l p : Address→ℚ) (hl : ∀ e, e≠[] → 0<(l e:ℝ)) :
    score s (fun i => (l i:ℝ)) hl (fun i => (p i:ℝ)) = (evaluate s l p : ℝ) := by
  simp [evaluate,score,stableScore,cast_mean,cast_kernel l hl,cast_balance]

namespace Witness

def observed : Finset Address := {[0],[1]}
def longStar : Finset Address := {[0],[1],[2],[3]}
def shortGraft : Finset Address := {[0],[1,0],[1,1]}

def unitLength (_ : Address) : ℚ := 1
def longLength (i : Address) : ℚ := if i=[2] ∨ i=[3] then 10 else 1
def shortLength (i : Address) : ℚ :=
  if i=[1] then 9/10 else if i=[1,0] ∨ i=[1,1] then 1/10 else 1

def oldMass (a : ℚ) (i : Address) : ℚ :=
  if i=[0] then a else if i=[1] then 1-a else 0

def longMass (i : Address) : ℚ :=
  if i=[0] then (49/50)*(7/10) else if i=[1] then (49/50)*(3/10)
  else if i=[2] ∨ i=[3] then 1/100 else 0

def shortMass (i : Address) : ℚ :=
  if i=[0] then (49/50)*(3/4) else if i=[1,0] then (49/50)*(1/4)
  else if i=[1,1] then 1/50 else 0

theorem unit_pos (i : Address) (_ : i≠[]) : 0<(unitLength i:ℝ) := by norm_num [unitLength]
theorem long_pos (i : Address) (_ : i≠[]) : 0<(longLength i:ℝ) := by
  unfold longLength
  split_ifs <;> norm_num
theorem short_pos (i : Address) (_ : i≠[]) : 0<(shortLength i:ℝ) := by
  unfold shortLength
  split_ifs <;> norm_num

noncomputable def realScore (s : Finset Address) (l p : Address→ℚ) (hl : ∀ e, e≠[] → 0<(l e:ℝ)) :=
  score s (fun i => (l i:ℝ)) hl (fun i => (p i:ℝ))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem observed_values :
    evaluate observed unitLength (oldMass (7/10)) = 21/25 ∧
    evaluate observed unitLength (oldMass (3/4)) = 3/4 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem restored_values :
    evaluate longStar longLength longMass = 5513213859130597/7123466333266560 ∧
    evaluate shortGraft shortLength shortMass = 10887749824/14050266875 := by decide +kernel

/-- Both observed trees have two unit branches. With the same missing mass
1/50, two long hidden leaves in the first and a short graft in the second
strictly reverse their reference-averaged balance ordering. -/
theorem ranking_reversal :
    realScore observed unitLength (oldMass (3/4)) unit_pos <
      realScore observed unitLength (oldMass (7/10)) unit_pos ∧
    realScore longStar longLength longMass long_pos <
      realScore shortGraft shortLength shortMass short_pos := by
  simp only [realScore,exact_score,observed_values.1,observed_values.2,
    restored_values.1,restored_values.2]
  norm_num

end Witness
end TreeInference.Addressed.RationalTree
