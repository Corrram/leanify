import GapUnblockJB1935.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1935.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1935 "article.tex" using GapUnblockJB1935.Proofs
