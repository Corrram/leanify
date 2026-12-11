import GapDeviceX6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceX6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceX6 "article.tex" using GapDeviceX6.Proofs
