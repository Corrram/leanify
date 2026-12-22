import GapUnblockJB386.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB386.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB386 "article.tex" using GapUnblockJB386.Proofs
