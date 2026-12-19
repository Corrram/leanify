import GapUnblockJB568.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB568.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB568 "article.tex" using GapUnblockJB568.Proofs
