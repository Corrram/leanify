import GapDeviceVA1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceVA1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceVA1 "article.tex" using GapDeviceVA1.Proofs
