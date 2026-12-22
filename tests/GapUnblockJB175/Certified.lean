import GapUnblockJB175.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB175.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB175 "article.tex" using GapUnblockJB175.Proofs
