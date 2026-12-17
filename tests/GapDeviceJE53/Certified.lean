import GapDeviceJE53.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE53.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE53 "article.tex" using GapDeviceJE53.Proofs
