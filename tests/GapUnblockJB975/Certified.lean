import GapUnblockJB975.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB975.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB975 "article.tex" using GapUnblockJB975.Proofs
