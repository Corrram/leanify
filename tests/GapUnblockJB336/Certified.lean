import GapUnblockJB336.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB336.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB336 "article.tex" using GapUnblockJB336.Proofs
