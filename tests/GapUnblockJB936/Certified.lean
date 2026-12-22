import GapUnblockJB936.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB936.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB936 "article.tex" using GapUnblockJB936.Proofs
