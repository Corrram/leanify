import GapDeviceQN2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceQN2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceQN2 "article.tex" using GapDeviceQN2.Proofs
