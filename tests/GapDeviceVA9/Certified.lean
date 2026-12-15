import GapDeviceVA9.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceVA9.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceVA9 "article.tex" using GapDeviceVA9.Proofs
