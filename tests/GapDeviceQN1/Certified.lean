import GapDeviceQN1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceQN1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceQN1 "article.tex" using GapDeviceQN1.Proofs
