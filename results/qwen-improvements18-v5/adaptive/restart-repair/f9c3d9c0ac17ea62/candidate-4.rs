verus! {
    impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
        proof fn lemma_serialize_injective(self: &Self, other: &Self) {
            reveal(Self::is_marshalable);
            reveal(Self::ghost_serialize);
            reveal(Self::view_equal);

            // Case split on the structure of the tuple
            assert(self.0.view_equal(&other.0) && self.1.view_equal(&other.1)) by {
                // Use the injectivity of serialization for each component
                self.0.lemma_serialize_injective(&other.0);
                self.1.lemma_serialize_injective(&other.1);
            };

            // If the serializations are equal, then the view_equal must hold
            assert(self.ghost_serialize() == other.ghost_serialize()) by {
                // The serialization of a tuple is the concatenation of the serializations of its components
                assert(self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize());
                // By the injectivity of the components, we know that:
                // self.0.ghost_serialize() == other.0.ghost_serialize() and
                // self.1.ghost_serialize() == other.1.ghost_serialize()
                self.0.lemma_serialize_injective(&other.0);
                self.1.lemma_serialize_injective(&other.1);
            };

            // Now we can conclude that the view_equal holds
            assert(self.view_equal(other));
        }
    }
}