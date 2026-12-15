import GapDeviceVA5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceVA5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceVA5 "article.tex" using GapDeviceVA5.Proofs
