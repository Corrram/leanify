import GapDeviceX5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceX5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceX5 "article.tex" using GapDeviceX5.Proofs
