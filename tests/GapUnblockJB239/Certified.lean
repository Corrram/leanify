import GapUnblockJB239.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB239.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB239 "article.tex" using GapUnblockJB239.Proofs
