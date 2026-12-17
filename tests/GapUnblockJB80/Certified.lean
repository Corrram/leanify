import GapUnblockJB80.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB80.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB80 "article.tex" using GapUnblockJB80.Proofs
