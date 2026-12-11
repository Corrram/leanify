import GapDeviceX3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceX3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceX3 "article.tex" using GapDeviceX3.Proofs
