import GapDeviceVA10.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceVA10.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceVA10 "article.tex" using GapDeviceVA10.Proofs
