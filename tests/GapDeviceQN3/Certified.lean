import GapDeviceQN3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceQN3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceQN3 "article.tex" using GapDeviceQN3.Proofs
