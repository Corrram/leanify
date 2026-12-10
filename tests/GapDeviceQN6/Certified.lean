import GapDeviceQN6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceQN6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceQN6 "article.tex" using GapDeviceQN6.Proofs
