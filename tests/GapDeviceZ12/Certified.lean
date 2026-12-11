import GapDeviceZ12.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceZ12.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceZ12 "article.tex" using GapDeviceZ12.Proofs
