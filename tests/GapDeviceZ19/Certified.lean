import GapDeviceZ19.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceZ19.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceZ19 "article.tex" using GapDeviceZ19.Proofs
