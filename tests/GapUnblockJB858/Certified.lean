import GapUnblockJB858.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB858.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB858 "article.tex" using GapUnblockJB858.Proofs
