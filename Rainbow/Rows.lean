import Rainbow.Template
import Rainbow.Bundle
namespace Rainbow.Tiers
open Cuts

inductive Rows {k : ℕ} (N : ℕ) : ℕ → ℕ → Money k → Prop
  | nil : Rows N 0 0 0
  | step {p U t : ℕ} {e g : Money k} (old : Rows N p U e) (pay : packets N t g) :
      Rows N (p+1) (U+t) (fun i => e i + g i)

end Rainbow.Tiers
