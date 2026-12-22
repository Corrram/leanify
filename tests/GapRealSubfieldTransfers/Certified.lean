import GapRealSubfieldTransfers.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRealSubfieldTransfers.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRealSubfieldTransfers "article.tex" using GapRealSubfieldTransfers.Proofs
