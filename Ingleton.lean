import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
/-! Positive normalized Ingleton violation, with natural logarithms. -/
namespace Ingleton
open Real

structure Atom where
  weight : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

abbrev Law := List Atom

-- Integer weights specify a rational probability law after normalization.
def total (p : Law) : ℕ := (p.map Atom.weight).sum

inductive Slot | A | B | C | D deriving DecidableEq
open Slot

def read (x : Atom) : Slot → ℕ
  | A => x.a
  | B => x.b
  | C => x.c
  | D => x.d

def mass (p : Law) (s : List Slot) (x : Atom) : ℕ :=
  total (p.filter fun y => s.map (read x) == s.map (read y))

-- Each atom contributes its weight times the log of its marginal mass.
-- Real.log 0 = 0, so zero weights make no contribution.
def terms (p : Law) (s : List Slot) : List (ℕ × ℕ) :=
  p.map fun x => (x.weight, mass p s x)

def entropy (p : Law) (s : List Slot) : ℝ :=
  log (total p) -
    ((terms p s).map fun e => (e.1 : ℝ) * log e.2).sum / total p

abbrev Profile := List Slot → ℝ

def mi (h : Profile) (i j : Slot) : ℝ :=
  h [i] + h [j] - h [i,j]

def cmi (h : Profile) (i j k : Slot) : ℝ :=
  h [i,k] + h [j,k] - h [k] - h [i,j,k]

def violation (h : Profile) : ℝ :=
  mi h A B - cmi h A B C - cmi h A B D - mi h C D

def joint (h : Profile) : ℝ := h [A,B,C,D]

def Beats (r : ℝ) : Prop := ∃ p : Law, 0 < total p ∧ 0 < joint (entropy p) ∧
  r < violation (entropy p) / joint (entropy p)

theorem expand (h : Profile) :
    violation h = h [A] + h [B] + h [A,B,C] + h [A,B,D] + h [C,D] -
      (h [A,B] + h [A,C] + h [A,D] + h [B,C] + h [B,D]) := by
  unfold violation mi cmi
  ring

end Ingleton
