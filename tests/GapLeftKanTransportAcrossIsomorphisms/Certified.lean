import GapLeftKanTransportAcrossIsomorphisms.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftKanTransportAcrossIsomorphisms.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftKanTransportAcrossIsomorphisms "article.tex" using GapLeftKanTransportAcrossIsomorphisms.Proofs
