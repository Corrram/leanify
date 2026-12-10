import GapDeviceQN4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceQN4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceQN4 "article.tex" using GapDeviceQN4.Proofs
